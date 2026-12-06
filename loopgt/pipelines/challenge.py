"""The challenge pipeline: ``auto-challenge`` drafts, reviews and seals one.

``auto_challenge`` turns one open question of a domain into a sealed
challenge (``challenges``), the way ``auto-setup`` seals a Setup. It works
on a challenge that is a draft, or that does not exist yet. A challenge that
is sealed or frozen is refused (``_draft_unit``): one whose calibration does
not count is calibrated by the owner, with ``attest``
(``docs/review_modes.md``, "What ``attest`` requires"). The pipeline resumes
from the state of the repository:

*   No challenge yet: the Modeler drafts it.
*   A challenge whose JSON file does not have its form, or whose
    calibration lacks a file or a kind it needs: the Modeler answers that.
*   A challenge whose files and what they import, with its calibration's,
    a completed review run saw as they are (``seal.review_scope``): with
    ``VERDICT: APPROVE`` it is sealed at once if this command started that
    run, in an earlier attempt (``setup.own_approval``), and otherwise
    reviewed again, whoever made or committed the run; with another verdict
    the Modeler answers that review. A run that another run started backs
    none (``setup.review_records``).
*   Anything else: its calibration is proved, then it is reviewed as it is.

Every agent runs in place (``pipeline.run_in_place``): a run that commits
or switches branches stops the pipeline, for good.

Before the Modeler's first draft, and before the first review, the
misreadings of the question are listed, once (``misreadings``). Then, round
by round:

1.  The Modeler drafts or revises the challenge, if it has something to
    answer. It takes each baseline from the literature, with a citation
    that links to its source, and never from the question's bounds in
    ``frontier.md``: otherwise the question and the bound to beat would
    come from the same hand (``frontier``). It writes the calibration, its
    targets in ``<question>/calibration.json`` and their statements in
    ``Calibration.lean``, with a ``distinguish`` target per misreading, and
    no proof. Where a solution of a direction would be an instance, it also
    writes the challenge's certificate module (``lean_certificates``), with
    ``check_sound`` left as ``sorry``.
2.  The challenge must have its form, with a calibration of every kind it
    needs.
3.  The audit checks the calibration, and Lean builds the certificate
    module, if there is one. If a target is not proved, or the module does
    not build or Lean says that it uses ``sorry``, a Prover run proves what
    it can, in ``Calibration/Proof.lean`` and ``Certificate.lean``; the
    pipeline restores the challenge's files and those of its calibration if
    it changed them, and audits again. The module is not audited: a
    solution's audit decides whether ``check_sound`` holds. A target still
    not proved goes back to the Modeler with the Prover's report: a false
    target means that the definitions or the target are wrong, and one too
    hard to prove wants a smaller instance.
4.  The Setup Reviewer, in a fresh context, compares the challenge with the
    question and each baseline with its cited source, checks that the
    calibration rules out each misreading, and ends its review with a
    verdict.
5.  On ``APPROVE``, ``seal.seal`` runs its own checks, among them the build
    of the challenge's modules and the audit of its calibration, and seals
    the challenge with its calibration record. On anything else, the
    objections go back to the Modeler.

The pipeline audits and seals in the repository's work tree, with the Lean
runner it was given; ``seal-solutions`` audits the calibration again, in a
fresh work tree with no credentials, before it seals a solution. The
domain's Setup must be sealed or frozen, and the question open in the
domain's register. After each round the pipeline adds the round's runs to
the domain's record of runs, ``domains/<d>/runs.json`` (``unit_runs``).
With delivery it makes two commits: the challenge, its calibration and its
proofs, with the record of runs, which holds the runs of the command alone,
in all its attempts, besides HEAD's (``pipeline.keep_own_runs``); then the
review,
``sealed.lock`` and the index of the results, which it regenerates if it
differs from what the records generate (``ledger``). No human takes part,
so a sealed challenge is at review level ``agent``; a human raises it to
``human`` by reviewing and freezing its files (``docs/review_modes.md``).

The hypothesis of a reduction (``solutions``) arrives as a draft conjecture
challenge, in the reduction's pull request, often for a question that no
register has yet. The pipeline reviews it as it was submitted: the
reductions' proofs rest on its statement, so the Modeler only adds its
calibration, the pipeline stops if anything else of it changed, and a
review that asks for changes ends it. The agents read the challenge's Lean
file in place of the question's text. Once it seals such a challenge, the
pipeline registers its question: a section in ``frontier.md`` and the next
number in ``questions.json``, committed with the seal.
"""

from collections.abc import Mapping
import dataclasses
import datetime
import pathlib
import shutil

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import challenge_tasks
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import misreadings
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from loopgt.pipelines import stall
from loopgt.records import frontier
from loopgt.records import lean_certificates
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import sources
from loopgt.records import unit_runs

DRAFTER_ROLE = setup.MODELER_ROLE
DEFAULT_MAX_ROUNDS = 3
# What the misreading run writes in its run's directory, and what the
# pipeline keeps there (``misreadings``).
MISREADINGS_NAME = misreadings.NAME
MISREADINGS_RECORD = misreadings.RECORD
# What the Prover writes in its run's directory about the targets it did
# not prove.
PROVER_REPORT_NAME = challenge_tasks.PROVER_REPORT_NAME
last_misreadings = misreadings.last
assumed_by = challenge_tasks.assumed_by
describe_question = challenge_tasks.describe_question

# Where the pipeline goes next.
_DRAFT = 'draft'
_PROVE = 'prove'
_REVIEW = 'review'
_SEAL = 'seal'


@dataclasses.dataclass(frozen=True)
class ChallengeOptions:
    """Options of the unattended challenge pipeline.

    Attributes:
        max_rounds: How many rounds to try. A round ends with a review or
            with a check that sends the challenge back to the Modeler.
        kind: The kind of a new challenge, ``bound`` or ``conjecture``;
            the Modeler may still change it.
        permission: Permission level of every agent, or None for the
            environment's level and then ``DEFAULT_PERMISSION``.
        skip_build: Seal without requiring the Lean modules to build, and
            without auditing the calibration: the challenge is then not
            calibrated (``seal.uncalibrated``).
        allow_unlocked: Start runs even if ``freeze.check`` reports
            problems.
        deliver: One of ``delivery.LEVELS``. From ``commit`` on, a sealed
            challenge is committed as two commits, the draft and the seal
            (module docstring), on a ``seal/`` branch if HEAD is on
            ``main``; any other branch but a ``seal/`` one is refused
            (``pipeline.check_seal_branch``).
        bot: The agents act on GitHub as the bot (``run_record.RunOptions``).
    """
    max_rounds: int = DEFAULT_MAX_ROUNDS
    kind: str = challenges.BOUND
    permission: str | None = None
    skip_build: bool = False
    allow_unlocked: bool = False
    deliver: str = delivery.NONE
    bot: bool = False


@dataclasses.dataclass(frozen=True)
class ChallengeOutcome:
    """Result of the unattended challenge pipeline.

    Attributes:
        sealed: Whether the challenge was sealed.
        rounds: Number of rounds that were started.
        run_ids: The runs, in order.
        entry: The ``sealed.lock`` entry, or None.
        last_objection: Why the last round did not end in a seal, or ''.
        resumed_from: Where the pipeline started: ``draft`` (a new
            challenge, or a review or a failed check to answer), ``prove``
            (the calibration, then the review) or ``seal``.
        delivered: What delivery did.
        review_rounds: If the round limit was reached, every review of the
            challenge that ``runs/`` holds, oldest first; otherwise empty.
    """
    sealed: bool
    rounds: int
    run_ids: tuple[str, ...]
    entry: dict | None = None
    last_objection: str = ''
    resumed_from: str = _DRAFT
    delivered: delivery.Delivered = delivery.Delivered()
    review_rounds: stall.Rounds = ()


@dataclasses.dataclass(frozen=True)
class _Challenge:
    """The fixed inputs of one challenge pipeline invocation.

    Attributes:
        context: The pipeline context.
        subject: The challenge and its question, as the tasks name them.
        options: Round limit, run flags and delivery.
        build_runner: Replaces Lean in tests.
        git_runner: Replaces git and gh in tests.
        assumed_by: The reductions that assume the challenge, which is then
            reviewed as it was submitted.
    """
    context: pipeline.Context
    subject: challenge_tasks.Subject
    options: ChallengeOptions
    build_runner: lean_audit.Runner
    git_runner: delivery.Runner
    assumed_by: tuple[str, ...] = ()

    @property
    def unit(self) -> seal.Unit:
        """The challenge's unit."""
        return self.subject.unit

    def run(self,
            role: str,
            task: str,
            review_unit: str | None = None) -> run_record.RunRecord:
        """Runs a role in place (``pipeline.run_in_place``)."""
        return pipeline.run_in_place(
            self.context, delivery.Repository(self.context.root,
                                              self.git_runner), role, task,
            review_unit)


@dataclasses.dataclass
class _State:
    """Where the pipeline stands between rounds.

    Attributes:
        step: What comes next: ``draft``, ``prove``, ``review`` or
            ``seal``.
        objection: What the Modeler must answer next, or ''.
        reviewed: Whether the objection is a review's.
        review_run: The approving review run, once there is one.
        entry: The ``sealed.lock`` entry, once sealed.
        misreadings: The misreadings of the question, once listed.
        audit: The calibration's targets with their axioms, once proved.
    """
    step: str
    objection: str = ''
    reviewed: bool = False
    review_run: str | None = None
    entry: dict | None = None
    misreadings: str | None = None
    audit: dict[str, list[str]] | None = None


def _files(root: pathlib.Path, unit: seal.Unit) -> list[str]:
    """The content of the challenge, and its material."""
    return [*seal.required_files(root, unit), *seal.material_files(root, unit)]


def _certificate_files(root: pathlib.Path, unit: seal.Unit) -> list[str]:
    """The declaration and the certificate module of the challenge, those
    that exist."""
    return [
        name for name in (
            lean_certificates.declaration_file(unit.domain, unit.question),
            lean_certificates.lean_file(domains.load(
                root, unit.domain), unit.question)) if (root / name).is_file()
    ]


def _records(root: pathlib.Path, unit: seal.Unit) -> list[str]:
    """The records of the challenge's sources, if the Modeler wrote them
    (``sources.challenge_path``)."""
    path = sources.challenge_path(unit.domain, unit.question)
    return [path] if (root / path).is_file() else []


def _unverified(root: pathlib.Path, unit: seal.Unit, review: str) -> list[str]:
    """Writes the sources that the review could not read in full, from its
    section "Unverified sources", beside the challenge
    (``sources.unverified_path``), and returns the file; none if the review
    has no such section."""
    found = claim_review.unverified_sources(
        (root / review).read_text(encoding='utf-8'))
    if found is None:
        return []
    path = sources.unverified_path(unit.domain, unit.question)
    (root / path).parent.mkdir(parents=True, exist_ok=True)
    (root / path).write_text(sources.render_unverified(found), encoding='utf-8')
    return [path]


def _exists(root: pathlib.Path, unit: seal.Unit) -> bool:
    return any((root / name).exists() for name in _files(root, unit))


def _misreadings(challenge: _Challenge, state: _State) -> str:
    """The misreadings of the question: the last list, or a new one."""
    if state.misreadings is None:
        subject = challenge.subject
        state.misreadings = misreadings.last(
            subject.root, subject.unit) or misreadings.make(
                challenge.context, subject.unit, subject.question,
                subject.assumed, challenge.git_runner)
    return state.misreadings


def _precheck(root: pathlib.Path, unit: seal.Unit) -> str:
    """Runs the non-LLM checks that need no review. Returns an objection."""
    missing = [
        name for name in seal.required_files(root, unit)
        if not (root / name).is_file()
    ]
    if missing:
        return f'Files of the challenge are missing: {", ".join(missing)}'
    try:
        found = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        return ('The challenge\'s JSON file or its calibration does not have '
                f'its form: {error}')
    problems = challenges.calibration_problems(found)
    if problems:
        return ('The challenge\'s calibration lacks what `seal` requires '
                '(docs/domain_packs.md, "Calibration of a challenge"):\n' +
                '\n'.join(f'*   {problem}' for problem in problems))
    missing = [
        name for name in seal.material_files(root, unit)
        if not (root / name).is_file()
    ]
    if missing:
        return f'Files of the calibration are missing: {", ".join(missing)}'
    problem = _certificate_problem(root, unit, found)
    if problem:
        return problem
    try:
        seal.review_scope(root, unit)
    except (seal.SealError, domains.DomainError) as error:
        return ('What the challenge or its calibration imports cannot be '
                f'reviewed or sealed: {error}. Import the Setup, the Core, '
                'libraries and other sealed units only; a calibration keeps '
                'its statements in Calibration.lean itself')
    return ''


def _certificate_problem(root: pathlib.Path, unit: seal.Unit,
                         found: challenges.Challenge) -> str:
    """Checks the files of the challenge's certificate module: both or
    neither, and the declaration in its form. Returns an objection."""
    files = _certificate_files(root, unit)
    if len(files) == 1:
        return ('A certificate module has its declaration and its Lean file; '
                f'only {files[0]} exists (docs/domain_packs.md, "Certificates '
                'checked in Lean")')
    try:
        lean_certificates.load_declaration(root, found)
    except lean_certificates.CertificateError as error:
        return ('The declaration of the certificate module does not have its '
                f'form: {error}')
    return ''


def _certificate_status(challenge: _Challenge) -> dict[str, str]:
    """Builds the challenge's certificate module, if it has one.

    Returns:
        Its ``check_sound``, with ``build_failed`` if the module does not
        build or ``sorry`` if Lean says that it uses ``sorry``; nothing
        otherwise. This decides only what the Prover is asked: the audit of
        each solution decides whether ``check_sound`` holds.
    """
    root, unit = challenge.context.root, challenge.unit
    if len(_certificate_files(root, unit)) < 2:
        return {}
    domain = domains.load(root, unit.domain)
    theorem = (f'{lean_certificates.namespace(unit.domain, unit.question)}.'
               f'{lean_certificates.SOUNDNESS}')
    returncode, output = challenge.build_runner(
        ['lake', 'build',
         lean_certificates.module(domain, unit.question)], root)
    if returncode != 0:
        return {theorem: lean_audit.BUILD_FAILED}
    if "declaration uses 'sorry'" in output:
        return {theorem: lean_audit.SORRY}
    return {}


def _audit_calibration(
        challenge: _Challenge) -> tuple[dict[str, list[str]], dict[str, str]]:
    """Audits the challenge's calibration.

    Returns:
        The targets proved from the standard axioms alone, with their
        axioms, and every other target with its status.
    """
    root, unit = challenge.context.root, challenge.unit
    targets = challenges.load(root, unit.domain, unit.question).calibration
    try:
        results = lean_audit.audit(root,
                                   domains.load(root, unit.domain),
                                   runner=challenge.build_runner,
                                   unit=unit.name)
    except (lean_audit.FrozenFilesChangedError,
            lean_audit.LeanNotFoundError) as error:
        raise pipeline.PipelineError(
            f'{unit.name}: the audit did not run: {error}') from error
    found = {result.theorem: result for result in results}
    proved, open_targets = {}, {}
    for target in targets or ():
        result = found.get(target.theorem, found.get(''))
        if (result is not None and result.status == lean_audit.PROVED and
                not result.literature_axioms):
            proved[target.theorem] = list(result.axioms)
        else:
            open_targets[target.theorem] = (result.status if result is not None
                                            else 'not audited')
    return proved, open_targets


def _restore(challenge: _Challenge, files: Mapping[str, bytes | None]) -> None:
    """Puts back the files of a snapshot that a run changed."""
    root = challenge.context.root
    restored = []
    for name, data in files.items():
        path = root / name
        if (path.read_bytes() if path.is_file() else None) == data:
            continue
        restored.append(name)
        if data is None:
            path.unlink()
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    if restored:
        challenge.context.log(f'{challenge.unit.name}: restored what the '
                              f'Prover changed: {", ".join(restored)}')


def _run_prover(challenge: _Challenge, open_targets: dict[str, str]) -> str:
    """Runs the Prover, then puts back the challenge's files and its
    calibration's, which it may not change.

    Returns:
        The Prover's run.
    """
    root, unit = challenge.context.root, challenge.unit
    files = {
        name: (root / name).read_bytes() if (root / name).is_file() else None
        for name in _files(root, unit)
    }
    record = challenge.run(
        pipeline.PROVER_ROLE,
        challenge_tasks.prover(challenge.subject, open_targets))
    _restore(challenge, files)
    pipeline.require_ok(record)
    return record.run_id


def _prove(challenge: _Challenge, state: _State) -> str:
    """Proves the challenge's calibration: audits it, runs the Prover once on
    the targets that are not proved, and audits again (module docstring).

    Returns:
        An objection for the Modeler, or '' once every target is proved.
    """
    root, unit = challenge.context.root, challenge.unit
    if challenge.options.skip_build:
        challenge.context.log(f'{unit.name}: the build is skipped, so the '
                              'calibration is not audited, and the seal will '
                              'not calibrate the challenge')
        return ''
    state.audit, open_targets = _audit_calibration(challenge)
    open_targets.update(_certificate_status(challenge))
    if not open_targets:
        return ''
    run_id = _run_prover(challenge, open_targets)
    state.audit, open_targets = _audit_calibration(challenge)
    open_targets.update(_certificate_status(challenge))
    if not open_targets:
        return ''
    state.audit = None
    report = root / paths.RUNS_DIR / run_id / PROVER_REPORT_NAME
    told = (report.read_text(
        encoding='utf-8').strip() if report.is_file() else '')
    return ('A Prover could not prove these targets: ' + ', '.join(
        f'`{name}` ({status})' for name, status in open_targets.items()) +
            '. A false target means that the definitions or the target are '
            'wrong: find which, and fix it. A target that is true but too '
            'hard to prove wants one of the same kind on a smaller instance. '
            'The Prover\'s report' + (f':\n\n{told}' if told else ' is empty.'))


def _review(challenge: _Challenge, state: _State) -> str:
    """Runs the Setup Reviewer and keeps a copy of its review."""
    root, unit = challenge.context.root, challenge.unit
    review_path = root / challenge.subject.review_file
    # A stale verdict must not survive a review that writes nothing.
    review_path.unlink(missing_ok=True)
    task = challenge_tasks.reviewer(challenge.subject,
                                    _misreadings(challenge, state), state.audit)
    run_id = pipeline.require_ok(
        challenge.run(seal.SETUP_REVIEWER_ROLE, task, unit.name))
    if review_path.is_file():
        shutil.copyfile(review_path,
                        root / paths.RUNS_DIR / run_id / review_path.name)
    return run_id


def _start(challenge: _Challenge) -> _State:
    """Decides where an existing challenge starts."""
    root, unit = challenge.context.root, challenge.unit
    review_file = challenge.subject.review_file
    if not _exists(root, unit):
        return _State(_DRAFT)
    objection = _precheck(root, unit)
    if objection:
        return _State(_DRAFT, objection=objection)
    state = _State(_PROVE)
    approved = setup.own_approval(challenge.context,
                                  unit,
                                  review_file=review_file)
    if approved is not None:
        state.step, state.review_run = _SEAL, approved
        return state
    record = setup.last_review_run(root, unit)
    if (record is None or not setup.reviewed_as_is(root, unit, record) or
            record.get('review_sha256') != freeze.current_digest(
                root, review_file)):
        return state
    found = seal.verdict(root / review_file)
    if found == seal.APPROVE:
        challenge.context.log(f'{unit.name}: review run {record.get("run_id")} '
                              'approves, but this command did not start it: '
                              'review again')
    elif found is not None:
        state.step, state.reviewed = _DRAFT, True
        state.objection = challenge_tasks.review_objection(challenge.subject)
    return state


def _hypothesis_parts(root: pathlib.Path,
                      unit: seal.Unit) -> tuple[bytes | None, dict | None]:
    """What the calibration of a hypothesis must leave as it was: its Lean
    file and its JSON file."""
    lean_file = root / challenges.lean_file(domains.load(root, unit.domain),
                                            unit.question)
    record = pipeline.read_json(
        root / challenges.json_file(unit.domain, unit.question))
    return (lean_file.read_bytes() if lean_file.is_file() else None), record


def _draft(challenge: _Challenge, state: _State) -> None:
    """Runs the Modeler on the challenge and checks what it wrote.

    Raises:
        PipelineError: For the hypothesis of a reduction, if a review asked
            for changes, its files are missing, or the Modeler changed it
            beyond its calibration.
    """
    root, unit = challenge.context.root, challenge.unit
    submitted = None
    if challenge.assumed_by:
        if state.reviewed or not _exists(root, unit):
            raise pipeline.PipelineError(
                f'{unit.name} is the hypothesis of '
                f'{", ".join(challenge.assumed_by)}, so it is reviewed as it '
                'was submitted and not drafted again: '
                f'{state.objection or "its files are missing"}')
        submitted = _hypothesis_parts(root, unit)
    task = challenge_tasks.drafter(challenge.subject,
                                   _misreadings(challenge, state),
                                   state.objection)
    pipeline.require_ok(challenge.run(DRAFTER_ROLE, task))
    if submitted is not None and _hypothesis_parts(root, unit) != submitted:
        raise pipeline.PipelineError(
            f'{unit.name} is the hypothesis of '
            f'{", ".join(challenge.assumed_by)}, and the Modeler changed more '
            'of it than its calibration: restore its statement as it was '
            'submitted')
    state.reviewed = False
    state.objection = _precheck(root, unit)


def _round(challenge: _Challenge, state: _State) -> None:
    """Runs one round from ``state.step`` and updates ``state``."""
    root, unit = challenge.context.root, challenge.unit
    if state.step == _DRAFT:
        _draft(challenge, state)
        if state.objection:
            return
        state.step = _PROVE
    if state.step == _PROVE:
        state.objection = _precheck(root, unit) or _prove(challenge, state)
        if state.objection:
            state.step = _DRAFT
            return
        state.step = _REVIEW
    if state.step == _REVIEW:
        state.review_run = _review(challenge, state)
        if seal.verdict(root / challenge.subject.review_file) != seal.APPROVE:
            state.step = _DRAFT
            state.objection = challenge_tasks.review_objection(
                challenge.subject)
            state.reviewed = True
            return
    try:
        state.entry = seal.seal(root,
                                unit.name,
                                state.review_run,
                                skip_build=challenge.options.skip_build,
                                runner=challenge.build_runner)
    except seal.SealError as error:
        state.step = _DRAFT
        state.objection = f'Sealing was refused: {error}'


def _register(challenge: _Challenge) -> bool:
    """Registers the question of a sealed hypothesis that no register has.

    Returns:
        Whether it registered it.
    """
    root, unit = challenge.context.root, challenge.unit
    if unit.question in questions.load(root, unit.domain):
        return False
    file = root / frontier.path(unit.domain)
    text = file.read_text(encoding='utf-8') if file.is_file() else ''
    lean_file = challenges.lean_file(domains.load(root, unit.domain),
                                     unit.question)
    claims = ', '.join(f'`{claim}`' for claim in challenge.assumed_by)
    parts = {
        'Id': f'`{unit.question}`',
        'Question': f'Does the conjecture of the challenge `{unit.name}` '
                    f'hold? It is `stmt` in `{lean_file}`.',
        'Lower bound': 'None: a conjecture has no bounds.',
        'Upper bound': 'None: a conjecture has no bounds.',
        'Our claims': f'The reductions {claims} assume it.',
        'Beyond the Setup': 'Nothing.',
    }
    file.write_text(frontier.with_question(
        text, f'The conjecture `{unit.question}`', parts,
        f'Open questions on `{unit.domain}`'),
                    encoding='utf-8')
    return questions.update(
        root, unit.domain,
        datetime.datetime.now(datetime.timezone.utc).date(),
        pipeline.numbers_elsewhere(
            delivery.Repository(root, challenge.git_runner)))


def _record_runs(challenge: _Challenge, round_number: int) -> None:
    """Adds the runs of a round, and those they started, to the domain's
    record of runs (``unit_runs``)."""
    root, domain = challenge.context.root, challenge.unit.domain
    try:
        unit_runs.record_runs(root, f'{paths.DOMAINS_DIR}/{domain}',
                              [(run_id, round_number)
                               for run_id in unit_runs.with_descendants(
                                   root, challenge.context.run_ids)])
    except unit_runs.RunsError as error:
        challenge.context.log(f'{domain}: {unit_runs.FILE_NAME} not updated: '
                              f'{error}')


def _deliver(challenge: _Challenge,
             rounds: int,
             registered: bool = False) -> delivery.Delivered:
    """Commits the draft and then the seal (module docstring), and pushes as
    asked.

    Always as the owner, even when the agents acted as the bot: the seal
    changes a protected path. The seal's commit carries the domain's open
    questions only if the pipeline registered the question (``registered``).
    """
    level = challenge.options.deliver
    if level == delivery.NONE:
        return delivery.Delivered()
    root, unit = challenge.context.root, challenge.unit
    repository = delivery.Repository(root, challenge.git_runner)
    branch = repository.branch()
    if branch == delivery.DEFAULT_BRANCH:
        branch = (f'{delivery.SEAL_PREFIX}{delivery.slug(unit.question)}-'
                  f'{delivery.stamp()}')
        repository.switch_new(branch)
    pipeline.keep_own_runs(root, repository,
                           f'{paths.DOMAINS_DIR}/{unit.domain}',
                           challenge.context.session.run_ids,
                           challenge.context.log)
    work = [
        *_files(root, unit), *freeze.expand_entries(root, [
            challenges.calibration_proof_dir(domains.load(root, unit.domain),
                                             unit.question)
        ]), *_certificate_files(root, unit), *_records(root, unit),
        *unit_runs.committed_paths(f'{paths.DOMAINS_DIR}/{unit.domain}')
    ]
    lock = [
        challenge.subject.review_file, freeze.SEAL_NAME, ledger.INDEX_PATH,
        *_unverified(root, unit, challenge.subject.review_file)
    ]
    if registered:
        lock += [frontier.path(unit.domain), questions.path(unit.domain)]
    # A question's id has at most 40 characters, so a subject fits in 72.
    commits = [
        commit for commit in (
            repository.commit(
                f'Draft the challenge {unit.question}\n\nThe challenge '
                f'{unit.name}, as its agent review requires.', work),
            repository.commit(
                f'Seal the challenge {unit.question}\n\nThe challenge '
                f'{unit.name}, after its agent review.', lock),
        ) if commit
    ]
    body = (f'Sealed by `auto-challenge` after {rounds} round(s). Review '
            f'level: `{seal.AGENT}`; no human has compared the challenge with '
            'its question and its sources.\n\nRuns: '
            f'{", ".join(challenge.context.run_ids) or "none"}.')
    return delivery.publish(repository, level, branch, commits,
                            f'Seal the challenge {unit.question}', body)


def _refusal(root: pathlib.Path, unit: seal.Unit, current: str) -> str:
    """Says why the pipeline does not take a challenge that is sealed or
    frozen, and, if its calibration does not count, what the owner does."""
    said = f'{unit.name} is already at review level "{current}"'
    reason = seal.uncalibrated(root, unit.name)
    if reason is None:
        return said
    if current == seal.HUMAN:
        return (f'{said}, but it is not calibrated ({reason}). A challenge '
                'is calibrated before it is frozen: the owner takes it out of '
                'FROZEN first')
    return (f'{said}, but it is not calibrated ({reason}). auto-challenge '
            'does not calibrate a sealed challenge: the owner does, by hand, '
            'on a review of its calibration alone, with `python -m loopgt '
            f'attest {unit.name} --review <run>` (docs/review_modes.md, '
            '"What `attest` requires")')


def _draft_unit(root: pathlib.Path, domain: str, question: str) -> seal.Unit:
    """Returns the challenge's unit, if the pipeline may work on it.

    Raises:
        PipelineError: If the name or the domain is not valid, the Setup is a
            draft, or the challenge is not a draft (``_refusal``).
    """
    try:
        unit = seal.parse_unit(f'{domain}@{question}')
        domains.load(root, domain)
    except (seal.SealError, domains.DomainError) as error:
        raise pipeline.PipelineError(str(error)) from error
    if seal.level(root, domain) == seal.DRAFT:
        raise pipeline.PipelineError(
            f'the Setup of {domain} is a draft: seal or freeze it before its '
            'questions become challenges')
    current = seal.level(root, unit.name)
    try:
        sealed = unit.name in freeze.read_seals(root)
    except ValueError as error:
        raise pipeline.PipelineError(str(error)) from error
    if current == seal.DRAFT and sealed:
        raise pipeline.PipelineError(
            f'{unit.name} has a seal, but its files are not those it seals: '
            'restore them, or the owner unseals it first')
    if current != seal.DRAFT:
        raise pipeline.PipelineError(_refusal(root, unit, current))
    return unit


def _invocation(root: pathlib.Path, domain: str, question: str,
                options: ChallengeOptions, environ: Mapping[str, str] | None,
                executor: runner.Executor, build_runner: lean_audit.Runner,
                git_runner: delivery.Runner, log: pipeline.Log,
                session: pipeline.Session | None) -> _Challenge:
    """The fixed inputs of the pipeline (``auto_challenge``).

    Raises:
        PipelineError: As ``auto_challenge``.
    """
    unit = _draft_unit(root, domain, question)
    claims = tuple(assumed_by(root, domain, question))
    return _Challenge(
        pipeline.make_context(root,
                              options.permission,
                              options.allow_unlocked,
                              environ,
                              executor,
                              log,
                              bot=options.bot,
                              roles=(DRAFTER_ROLE, seal.SETUP_REVIEWER_ROLE,
                                     pipeline.PROVER_ROLE),
                              session=session),
        challenge_tasks.Subject(root, unit,
                                describe_question(root, domain, question),
                                bool(claims), options.kind), options,
        build_runner, git_runner, claims)


def _done(challenge: _Challenge, state: _State, rounds: int,
          resumed_from: str) -> ChallengeOutcome:
    """Ends a pipeline that sealed the challenge: registers the question of
    a hypothesis, regenerates the index and delivers (module docstring)."""
    root, unit = challenge.context.root, challenge.unit
    challenge.context.log(f'{unit.name}: sealed on review run '
                          f'{state.review_run}')
    registered = bool(challenge.assumed_by) and _register(challenge)
    if registered:
        challenge.context.log(f'registered the question {unit.question}')
    if ledger.update_index(root):
        challenge.context.log(f'regenerated {ledger.INDEX_PATH}')
    return ChallengeOutcome(sealed=True,
                            rounds=rounds,
                            run_ids=tuple(challenge.context.run_ids),
                            entry=state.entry,
                            resumed_from=resumed_from,
                            delivered=_deliver(challenge, rounds, registered))


def auto_challenge(root: pathlib.Path,
                   domain: str,
                   question: str,
                   options: ChallengeOptions = ChallengeOptions(),
                   environ: Mapping[str, str] | None = None,
                   executor: runner.Executor = runner.run_subprocess,
                   build_runner: lean_audit.Runner = lean_audit.run_subprocess,
                   git_runner: delivery.Runner = delivery.run_subprocess,
                   log: pipeline.Log = pipeline.log_to_stderr,
                   session: pipeline.Session | None = None) -> ChallengeOutcome:
    """Drafts, reviews and seals the challenge of an open question.

    Args:
        root: Repository root.
        domain: The question's domain, whose Setup is sealed or frozen.
        question: The question's id, open in the domain's register.
        options: Round limit, run flags and delivery.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        build_runner: Replaces Lean in tests: the audit of the calibration
            and the build that ``seal`` requires.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.
        session: The session of the command, which every attempt of it
            shares (``pipeline.Session``); a new one if None.

    Returns:
        The outcome. ``sealed`` is False if the round limit was reached;
        the challenge is then left as a draft with the last review in place,
        and ``review_rounds`` holds its reviews for the stall report.

    Raises:
        PipelineError: If an agent run fails, changes protected files,
            commits or switches branches, the Setup is a draft, the question
            is not open, the challenge is not a draft, or the branch cannot
            take the requested delivery.
        backends.BackendError: If no backend can be chosen for a role.
        delivery.DeliveryError: If a git or gh command fails.
    """
    pipeline.require_idle(root)
    pipeline.check_seal_branch(root, options.deliver, git_runner)
    challenge = _invocation(root, domain, question, options, environ, executor,
                            build_runner, git_runner, log, session)
    state = _start(challenge)
    resumed_from = state.step
    log(f'{challenge.unit.name}: starting with {state.step}')
    for round_number in range(1, options.max_rounds + 1):
        log(f'{challenge.unit.name}: round {round_number} of '
            f'{options.max_rounds}')
        try:
            _round(challenge, state)
        finally:
            _record_runs(challenge, round_number)
        if state.entry is not None:
            return _done(challenge, state, round_number, resumed_from)
    return ChallengeOutcome(sealed=False,
                            rounds=options.max_rounds,
                            run_ids=tuple(challenge.context.run_ids),
                            last_objection=state.objection,
                            resumed_from=resumed_from,
                            review_rounds=setup.review_rounds(
                                root, challenge.unit))
