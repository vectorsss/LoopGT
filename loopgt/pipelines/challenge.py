"""The challenge pipeline: ``auto-challenge`` seals a challenge, or
calibrates one that is sealed.

``auto_challenge`` works on the challenge (``challenges``) of one open
question, in the mode that the repository decides (``_unit``):

*   **draft**: the challenge is a draft. The pipeline drafts, calibrates,
    reviews and seals it, as ``auto-setup`` seals a Setup.
*   **attest**: the challenge is sealed, not frozen, not stale and in the
    current layout, and no calibration record is in force for it
    (``attest.problem``). The pipeline writes its calibration alone, its
    material, and records it with ``seal.attest``, which never changes the
    seal: the units that import the challenge keep their levels. The rules
    of this mode are ``attest``'s.

Any other challenge is refused, with what a person does about it. The
pipeline resumes from the state of the repository:

*   No challenge yet, or no calibration of a sealed one: the Modeler writes
    it.
*   A challenge whose JSON file does not have its form, or whose
    calibration lacks a file or a kind it needs: the Modeler answers that.
*   A challenge whose files and what they import, or a calibration whose
    files and what they import, a completed review run of that kind saw as
    they are (``seal.review_scope``): with ``VERDICT: APPROVE`` it is
    sealed, or recorded, at once, if HEAD publishes that run as its record
    says (``setup.committed_review``), and otherwise reviewed again; with
    another verdict the Modeler answers that review. A run that a record
    rests on already backs no other, and a run that another run started
    backs none (``setup.review_records``).
*   Anything else: its calibration is proved, then it is reviewed as it is.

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
    no proof. For a sealed challenge it writes the calibration alone.
2.  The challenge must have its form, with a calibration of every kind it
    needs. A sealed challenge's targets are registered after the first
    check that passes, for this invocation (``attest.Registration``).
3.  The audit checks the calibration. If a target is not proved, a Prover
    run proves what it can, in ``Calibration/Proof.lean``; the pipeline
    restores the challenge's files and those of its calibration if it
    changed them, and audits again. A target still not proved goes back to
    the Modeler with the Prover's report: a false target means that the
    definitions or the target are wrong, and one too hard to prove wants a
    smaller instance. For a sealed challenge the Prover gives a verdict per
    target, and a refutation counts only with a proof of the target's
    negation (``attest.refuted``).
4.  The Setup Reviewer, in a fresh context, compares the challenge with the
    question and each baseline with its cited source, checks that the
    calibration rules out each misreading, and ends its review with a
    verdict. For a sealed challenge it reviews the calibration alone, a
    review of the kind ``calibration``, in
    ``<question>/calibration_review_agent.md``; the review of the content
    stays as it is.
5.  On ``APPROVE``, ``seal.seal`` runs its own checks, among them the build
    of the challenge's modules and the audit of its calibration, and seals
    the challenge with its calibration record; or ``seal.attest`` builds,
    audits and records the calibration of a sealed one. On anything else,
    the objections go back to the Modeler, but for a sealed challenge only
    those that change its calibration alone (``attest.blocked``).

For a sealed challenge the pipeline checks after every run that the content
is as it was sealed, and stops for a person (``attest.NeedsPerson``) where
``attest`` says: ``auto-paper`` then leaves the stage aside.

The pipeline audits, seals and attests in the repository's work tree, with
the Lean runner it was given; ``seal-solutions`` audits the calibration
again, in a fresh work tree with no credentials, before it seals a solution.
The domain's Setup must be sealed or frozen, and the question open in the
domain's register. After each round the pipeline adds the round's runs to
the domain's record of runs, ``domains/<d>/runs.json`` (``unit_runs``).
With delivery it makes two commits: the challenge, or the calibration
alone, with its proofs and the record of runs, which holds the runs of this
invocation alone besides HEAD's (``pipeline.keep_own_runs``); then the review,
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

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import runner
from loopgt.pipelines import attest
from loopgt.pipelines import challenge_tasks
from loopgt.pipelines import delivery
from loopgt.pipelines import misreadings
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from loopgt.pipelines import stall
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import unit_runs

DRAFTER_ROLE = setup.MODELER_ROLE
DEFAULT_MAX_ROUNDS = 3
# The two modes (module docstring).
DRAFT_MODE = 'draft'
ATTEST_MODE = 'attest'
# What the misreading run writes in its run's directory, and what the
# pipeline keeps there (``misreadings``).
MISREADINGS_NAME = misreadings.NAME
MISREADINGS_RECORD = misreadings.RECORD
# What the Prover writes in its run's directory about the targets.
PROVER_REPORT_NAME = attest.PROVER_REPORT_NAME
NeedsPerson = attest.NeedsPerson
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
            calibrated (``seal.uncalibrated``). A sealed challenge's
            calibration is never recorded without its audit.
        allow_unlocked: Start runs even if ``freeze.check`` reports
            problems.
        deliver: One of ``delivery.LEVELS``. From ``commit`` on, the work
            is committed as two commits (module docstring), on a ``seal/``
            branch if HEAD is on ``main``.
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
        last_objection: Why the last round did not end in a seal or a
            record, or ''.
        resumed_from: Where the pipeline started: ``draft`` (a new
            challenge or calibration, or a review or a failed check to
            answer), ``prove`` (the calibration, then the review) or
            ``seal`` (the seal, or the record).
        delivered: What delivery did.
        review_rounds: If the round limit was reached, every review of the
            challenge, or of its calibration, that ``runs/`` holds, oldest
            first; otherwise empty.
        mode: ``draft`` or ``attest`` (module docstring).
        attested: In attest mode, the key of the calibration record that
            ``seal.attest`` appended, or None.
    """
    sealed: bool
    rounds: int
    run_ids: tuple[str, ...]
    entry: dict | None = None
    last_objection: str = ''
    resumed_from: str = _DRAFT
    delivered: delivery.Delivered = delivery.Delivered()
    review_rounds: stall.Rounds = ()
    mode: str = DRAFT_MODE
    attested: str | None = None


@dataclasses.dataclass(frozen=True)
class _Challenge:
    """The fixed inputs of one challenge pipeline invocation.

    Attributes:
        context: The pipeline context.
        subject: The challenge, its question and its mode, as the tasks name
            them.
        options: Round limit, run flags and delivery.
        build_runner: Replaces Lean in tests.
        git_runner: Replaces git and gh in tests.
        assumed_by: The reductions that assume the challenge, which is then
            reviewed as it was submitted.
        content: In attest mode, the digests of the sealed content, which no
            run may change; None in draft mode.
    """
    context: pipeline.Context
    subject: challenge_tasks.Subject
    options: ChallengeOptions
    build_runner: lean_audit.Runner
    git_runner: delivery.Runner
    assumed_by: tuple[str, ...] = ()
    content: dict[str, str] | None = None

    @property
    def unit(self) -> seal.Unit:
        """The challenge's unit."""
        return self.subject.unit

    @property
    def attest(self) -> bool:
        """Whether this is the calibration of a sealed challenge."""
        return self.subject.attest

    @property
    def mode(self) -> str:
        """``draft`` or ``attest`` (module docstring)."""
        return ATTEST_MODE if self.attest else DRAFT_MODE

    @property
    def review_kind(self) -> str:
        """What the Setup Reviewer reviews: the content, or the calibration
        alone."""
        return (attestations.CALIBRATION_REVIEW
                if self.attest else attestations.CONTENT_REVIEW)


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
        misreadings_run: The directory in ``runs/`` that keeps them.
        audit: The calibration's targets with their axioms, once proved.
        registration: In attest mode, the registered targets, once
            registered.
        modeler_run: The Modeler's last run of this invocation.
        attested: In attest mode, the key of the record, once recorded.
    """
    step: str
    objection: str = ''
    reviewed: bool = False
    review_run: str | None = None
    entry: dict | None = None
    misreadings: str | None = None
    misreadings_run: str | None = None
    audit: dict[str, list[str]] | None = None
    registration: attest.Registration | None = None
    modeler_run: str | None = None
    attested: str | None = None


def _files(root: pathlib.Path, unit: seal.Unit) -> list[str]:
    """The content of the challenge, and its material."""
    return [*seal.required_files(root, unit), *seal.material_files(root, unit)]


def _exists(root: pathlib.Path, unit: seal.Unit) -> bool:
    return any((root / name).exists() for name in _files(root, unit))


def _misreadings(challenge: _Challenge, state: _State) -> str:
    """The misreadings of the question: the last list, or a new one."""
    if state.misreadings is None:
        subject = challenge.subject
        found = misreadings.found(
            subject.root, subject.unit) or (misreadings.make(
                challenge.context, subject.unit, subject.question,
                subject.assumed, challenge.git_runner))
        state.misreadings_run, state.misreadings = found
    return state.misreadings


def _precheck(root: pathlib.Path, unit: seal.Unit) -> str:
    """Runs the non-LLM checks that need no review. Returns an objection."""
    missing = [
        name for name in seal.required_files(root, unit)
        if not (root / name).is_file()
    ]
    if missing:
        return f'Files of the challenge are missing: {", ".join(missing)}'
    if challenges.legacy_calibration(root, unit.domain, unit.question):
        # The legacy layout, transitional: removed in PR C.
        return ('The challenge\'s JSON file lists its calibration under '
                f'"{challenges.CALIBRATION}": move the targets, as they are, '
                'to '
                f'{challenges.calibration_json(unit.domain, unit.question)}, '
                'and remove the key from the JSON file (docs/domain_packs.md, '
                '"Calibration of a challenge")')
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
    try:
        seal.review_scope(root, unit)
    except (seal.SealError, domains.DomainError) as error:
        return ('What the challenge or its calibration imports cannot be '
                f'reviewed or sealed: {error}. Import the Setup, the Core, '
                'libraries and other sealed units only; a calibration keeps '
                'its statements in Calibration.lean itself')
    return ''


def _check_content(challenge: _Challenge) -> None:
    """Checks that a sealed challenge's content is as it was sealed.

    Raises:
        PipelineError: If a run changed it.
    """
    if challenge.content is None:
        return
    found = seal.hashes(challenge.context.root, challenge.unit)
    if found != challenge.content:
        changed = sorted(name for name in set(found) | set(challenge.content)
                         if found.get(name) != challenge.content.get(name))
        raise pipeline.PipelineError(
            f'{challenge.unit.name}: a run changed its sealed content: '
            f'{", ".join(changed)}. Nothing is recorded; restore them with git')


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
    calibration's, which it may not change, and for a sealed challenge the
    negations of its targets (``attest.refutations``).

    Returns:
        The Prover's run.
    """
    root, unit = challenge.context.root, challenge.unit
    files = {
        name: (root / name).read_bytes() if (root / name).is_file() else None
        for name in _files(root, unit)
    }
    if challenge.attest:
        name = attest.refutations_file(domains.load(root, unit.domain),
                                       unit.question)
        files[name] = attest.refutations(root, unit).encode('utf-8')
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_bytes(files[name])
    record = pipeline.run_role(
        challenge.context, pipeline.PROVER_ROLE,
        challenge_tasks.prover(challenge.subject, open_targets))
    _restore(challenge, files)
    pipeline.require_ok(record)
    _check_content(challenge)
    return record.run_id


def _register_targets(challenge: _Challenge,
                      state: _State,
                      run_id: str | None = None) -> None:
    """Registers a sealed challenge's targets once its precheck passed, or
    compares them with their registration (``attest.Registration``).

    The registration is written in the directory of the Modeler's run after
    which it was made, or, for a calibration that passed its first precheck
    before any run of the Modeler, in that of the misreadings' run.

    Raises:
        NeedsPerson: As ``attest.check_targets``.
    """
    root, unit = challenge.context.root, challenge.unit
    if state.registration is not None:
        attest.check_targets(root, unit, state.registration)
        return
    if run_id is None:
        _misreadings(challenge, state)
        run_id = state.modeler_run or state.misreadings_run
    state.registration = attest.register(root, unit, challenge.content, run_id)
    challenge.context.log(f'{unit.name}: registered the targets ' +
                          ', '.join(sorted(state.registration.targets)))


def _prove(challenge: _Challenge, state: _State) -> str:
    """Proves the challenge's calibration: audits it, runs the Prover once on
    the targets that are not proved, and audits again (module docstring).

    Returns:
        An objection for the Modeler, or '' once every target is proved.

    Raises:
        NeedsPerson: In attest mode, as ``attest.after_prover``.
    """
    root, unit = challenge.context.root, challenge.unit
    if challenge.options.skip_build:
        challenge.context.log(f'{unit.name}: the build is skipped, so the '
                              'calibration is not audited, and the seal will '
                              'not calibrate the challenge')
        return ''
    if challenge.attest:
        _register_targets(challenge, state)
    state.audit, open_targets = _audit_calibration(challenge)
    if not open_targets:
        return ''
    run_id = _run_prover(challenge, open_targets)
    state.audit, open_targets = _audit_calibration(challenge)
    if challenge.attest:
        objection = attest.after_prover(root, unit, run_id, open_targets,
                                        state.registration,
                                        challenge.build_runner,
                                        challenge.context.log)
    elif open_targets:
        report = root / paths.RUNS_DIR / run_id / PROVER_REPORT_NAME
        told = (report.read_text(
            encoding='utf-8').strip() if report.is_file() else '')
        objection = (
            'A Prover could not prove these calibration targets: ' +
            ', '.join(f'`{name}` ({status})'
                      for name, status in open_targets.items()) +
            '. A false target means that the definitions or the target are '
            'wrong: find which, and fix it. A target that is true but too '
            'hard to prove wants one of the same kind on a smaller instance. '
            'The Prover\'s report' + (f':\n\n{told}' if told else ' is empty.'))
    else:
        objection = ''
    if objection:
        state.audit = None
    return objection


def _review(challenge: _Challenge, state: _State) -> str:
    """Runs the Setup Reviewer and keeps a copy of its review."""
    root, unit = challenge.context.root, challenge.unit
    review_path = root / challenge.subject.review_file
    # A stale verdict must not survive a review that writes nothing. The
    # review of a sealed challenge's content is another file.
    review_path.unlink(missing_ok=True)
    task = challenge_tasks.reviewer(challenge.subject,
                                    _misreadings(challenge, state), state.audit,
                                    state.registration)
    run_id = pipeline.require_ok(
        pipeline.run_role(challenge.context, seal.SETUP_REVIEWER_ROLE, task,
                          unit.name, challenge.review_kind))
    _check_content(challenge)
    if review_path.is_file():
        shutil.copyfile(review_path,
                        root / paths.RUNS_DIR / run_id / review_path.name)
    return run_id


def _answer(challenge: _Challenge) -> str:
    """Returns what a review that does not approve asks of the Modeler.

    Raises:
        NeedsPerson: In attest mode, as ``attest.answer``.
    """
    if challenge.attest:
        attest.answer(challenge.context.root, challenge.unit,
                      challenge.subject.review_file)
    return challenge_tasks.review_objection(challenge.subject)


def _last_review(challenge: _Challenge) -> dict | None:
    """The latest completed review run of the challenge, or of its
    calibration, that a resumed pipeline may continue from: in attest mode,
    none that a record rests on."""
    root, unit = challenge.context.root, challenge.unit
    records = setup.review_records(root, unit, challenge.review_kind)
    if challenge.attest:
        cited = attest.cited_runs(root)
        records = [
            record for record in records if record.get('run_id') not in cited
        ]
    return records[-1] if records else None


def _start(challenge: _Challenge) -> _State:
    """Decides where an existing challenge, or calibration, starts.

    Raises:
        NeedsPerson: In attest mode, if the review to answer asks what a
            calibration alone cannot do.
    """
    root, unit = challenge.context.root, challenge.unit
    review_file = challenge.subject.review_file
    if not _exists(root, unit) or (challenge.attest and not any(
        (root / name).exists() for name in seal.material_files(root, unit))):
        return _State(_DRAFT)
    objection = _precheck(root, unit)
    if objection:
        return _State(_DRAFT, objection=objection)
    state = _State(_PROVE)
    record = _last_review(challenge)
    if record is None or not setup.reviewed_as_is(
            root, unit, record, challenge.review_kind) or record.get(
                'review_sha256') != freeze.current_digest(root, review_file):
        return state
    found = seal.verdict(root / review_file)
    if found == seal.APPROVE and setup.committed_review(
            delivery.Repository(root, challenge.git_runner), unit, record):
        state.step, state.review_run = _SEAL, str(record.get('run_id'))
    elif found == seal.APPROVE:
        challenge.context.log(f'{unit.name}: HEAD does not publish review run '
                              f'{record.get("run_id")}: review again')
    elif found is not None:
        state.step, state.reviewed = _DRAFT, True
        state.objection = _answer(challenge)
    return state


def _hypothesis_parts(root: pathlib.Path,
                      unit: seal.Unit) -> tuple[bytes | None, dict | None]:
    """What the calibration of a hypothesis must leave as it was: its Lean
    file, and its JSON file but a calibration listed there."""
    lean_file = root / challenges.lean_file(domains.load(root, unit.domain),
                                            unit.question)
    record = pipeline.read_json(
        root / challenges.json_file(unit.domain, unit.question))
    record.pop(challenges.CALIBRATION, None)  # transitional: removed in PR C
    return (lean_file.read_bytes() if lean_file.is_file() else None), record


def _draft(challenge: _Challenge, state: _State) -> None:
    """Runs the Modeler on the challenge and checks what it wrote.

    Raises:
        PipelineError: For the hypothesis of a reduction, if a review asked
            for changes, its files are missing, or the Modeler changed it
            beyond its calibration; for a sealed challenge, if a run changed
            its content.
        NeedsPerson: For a sealed challenge, if the Modeler found a
            misreading that its definitions cannot tell apart, or changed a
            registered target as it may not.
    """
    root, unit = challenge.context.root, challenge.unit
    submitted = None
    if challenge.assumed_by and not challenge.attest:
        if state.reviewed or not _exists(root, unit):
            raise pipeline.PipelineError(
                f'{unit.name} is the hypothesis of '
                f'{", ".join(challenge.assumed_by)}, so it is reviewed as it '
                'was submitted and not drafted again: '
                f'{state.objection or "its files are missing"}')
        submitted = _hypothesis_parts(root, unit)
    task = challenge_tasks.drafter(challenge.subject,
                                   _misreadings(challenge, state),
                                   state.registration, state.objection)
    run_id = pipeline.require_ok(
        pipeline.run_role(challenge.context, DRAFTER_ROLE, task))
    _check_content(challenge)
    if submitted is not None and _hypothesis_parts(root, unit) != submitted:
        raise pipeline.PipelineError(
            f'{unit.name} is the hypothesis of '
            f'{", ".join(challenge.assumed_by)}, and the Modeler changed more '
            'of it than its calibration: restore its statement as it was '
            'submitted')
    state.modeler_run = run_id
    state.reviewed = False
    state.objection = _precheck(root, unit)
    if not challenge.attest:
        return
    told = attest.undistinguished(root, run_id)
    if told:
        raise NeedsPerson(
            f'{unit.name}: the Modeler found misreadings that the sealed '
            'definitions cannot tell apart from the question, so the '
            'challenge may not say what its question asks. A person reads '
            f'it, and {paths.RUNS_DIR}/{run_id}/'
            f'{attest.UNDISTINGUISHED_NAME}:\n\n{told}')
    if not state.objection:
        _register_targets(challenge, state, run_id)


def _attest(challenge: _Challenge, state: _State) -> None:
    """Records the calibration of a sealed challenge (``seal.attest``).

    Raises:
        NeedsPerson: If ``seal.attest`` refuses.
    """
    try:
        name, _ = seal.attest(challenge.context.root,
                              challenge.unit.name,
                              state.review_run,
                              runner=challenge.build_runner)
    except seal.SealError as error:
        raise NeedsPerson(
            f'{challenge.unit.name}: seal.attest refused its calibration: '
            f'{error}') from error
    state.attested = name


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
            state.objection = _answer(challenge)
            state.reviewed = True
            return
    if challenge.attest:
        _attest(challenge, state)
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
    """Commits the work and then the seal or the record (module docstring),
    and pushes as asked.

    Always as the owner, even when the agents acted as the bot: the seal
    and the record change a protected path. The seal's commit carries the
    domain's open questions only if the pipeline registered the question
    (``registered``).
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
                           challenge.context.run_ids, challenge.context.log)
    work = [
        *(seal.material_files(root, unit) if challenge.attest else _files(
            root, unit)), *freeze.expand_entries(root, [
                challenges.calibration_proof_dir(
                    domains.load(root, unit.domain), unit.question)
            ]), *unit_runs.committed_paths(f'{paths.DOMAINS_DIR}/{unit.domain}')
    ]
    lock = [challenge.subject.review_file, freeze.SEAL_NAME, ledger.INDEX_PATH]
    runs = ', '.join(challenge.context.run_ids) or 'none'
    # A question's id has at most 40 characters, so a subject fits in 72.
    if challenge.attest:
        messages = (f'Calibrate the challenge {unit.question}\n\nThe '
                    f'calibration of the sealed challenge {unit.name}, its '
                    'proofs and the runs that made them.',
                    f'Attest the calibration of {unit.question}\n\nThe '
                    f'calibration of {unit.name}, after its agent review; the '
                    'seal is as it was.')
        body = (f'Calibrated by `auto-challenge` after {rounds} round(s), '
                f'with no change to the seal of `{unit.name}`, whose review '
                f'level stays `{seal.AGENT}`.\n\nRuns: {runs}.')
    else:
        messages = (f'Draft the challenge {unit.question}\n\nThe challenge '
                    f'{unit.name}, as its agent review requires.',
                    f'Seal the challenge {unit.question}\n\nThe challenge '
                    f'{unit.name}, after its agent review.')
        body = (f'Sealed by `auto-challenge` after {rounds} round(s). Review '
                f'level: `{seal.AGENT}`; no human has compared the challenge '
                f'with its question and its sources.\n\nRuns: {runs}.')
        if registered:
            lock += [frontier.path(unit.domain), questions.path(unit.domain)]
    commits = [
        commit for commit in (repository.commit(messages[0], work),
                              repository.commit(messages[1], lock)) if commit
    ]
    return delivery.publish(repository, level, branch, commits,
                            messages[1].split('\n', 1)[0], body)


def _unit(root: pathlib.Path, domain: str,
          question: str) -> tuple[seal.Unit, str]:
    """Returns the challenge's unit and the pipeline's mode (module
    docstring).

    Raises:
        PipelineError: If the name or the domain is not valid, the Setup is a
            draft, or the challenge is neither a draft nor one to calibrate.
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
    if current == seal.DRAFT:
        return unit, DRAFT_MODE
    problem = attest.problem(root, unit)
    if problem is None:
        return unit, ATTEST_MODE
    raise pipeline.PipelineError(
        f'{unit.name} is already at review level "{current}", and {problem}')


def _invocation(root: pathlib.Path, domain: str, question: str,
                options: ChallengeOptions, environ: Mapping[str, str] | None,
                executor: runner.Executor, build_runner: lean_audit.Runner,
                git_runner: delivery.Runner, log: pipeline.Log) -> _Challenge:
    """The fixed inputs of the pipeline (``auto_challenge``).

    Raises:
        PipelineError: As ``auto_challenge``.
    """
    unit, mode = _unit(root, domain, question)
    content = None
    if mode == ATTEST_MODE:
        if options.skip_build:
            raise pipeline.PipelineError(
                f'{unit.name} is sealed, and its calibration is recorded only '
                'after its build and its audit: run without --skip-build')
        content = freeze.read_lock(root).units[unit.name]['files']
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
                                     pipeline.PROVER_ROLE)),
        challenge_tasks.Subject(root, unit,
                                describe_question(root, domain, question),
                                mode == ATTEST_MODE, bool(claims),
                                options.kind), options, build_runner,
        git_runner, claims, content)


def _done(challenge: _Challenge, state: _State, rounds: int,
          resumed_from: str) -> ChallengeOutcome:
    """Ends a pipeline that sealed the challenge or recorded its
    calibration: registers the question of a hypothesis, regenerates the
    index and delivers (module docstring)."""
    root, unit = challenge.context.root, challenge.unit
    challenge.context.log(f'{unit.name}: ' +
                          (f'calibrated, record {state.attested}' if state.
                           attested else 'sealed') +
                          f', on review run {state.review_run}')
    registered = (not challenge.attest and bool(challenge.assumed_by) and
                  _register(challenge))
    if registered:
        challenge.context.log(f'registered the question {unit.question}')
    if ledger.update_index(root):
        challenge.context.log(f'regenerated {ledger.INDEX_PATH}')
    return ChallengeOutcome(sealed=state.entry is not None,
                            rounds=rounds,
                            run_ids=tuple(challenge.context.run_ids),
                            entry=state.entry,
                            resumed_from=resumed_from,
                            delivered=_deliver(challenge, rounds, registered),
                            mode=challenge.mode,
                            attested=state.attested)


def auto_challenge(
        root: pathlib.Path,
        domain: str,
        question: str,
        options: ChallengeOptions = ChallengeOptions(),
        environ: Mapping[str, str] | None = None,
        executor: runner.Executor = runner.run_subprocess,
        build_runner: lean_audit.Runner = lean_audit.run_subprocess,
        git_runner: delivery.Runner = delivery.run_subprocess,
        log: pipeline.Log = pipeline.log_to_stderr) -> ChallengeOutcome:
    """Seals the challenge of an open question, or calibrates it if it is
    sealed (module docstring).

    Args:
        root: Repository root.
        domain: The question's domain, whose Setup is sealed or frozen.
        question: The question's id, open in the domain's register.
        options: Round limit, run flags and delivery.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        build_runner: Replaces Lean in tests: the audit of the calibration
            and the build that ``seal`` and ``seal.attest`` require.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.

    Returns:
        The outcome. If the round limit was reached, the challenge, or its
        calibration, is left as it is with the last review in place, and
        ``review_rounds`` holds its reviews for the stall report.

    Raises:
        NeedsPerson: If the calibration of a sealed challenge stops for a
            person (module docstring). Nothing is committed. It names the
            runs made, as does a PipelineError raised in a round.
        PipelineError: If an agent run fails or changes protected files, the
            Setup is a draft, the question is not open, the challenge is
            neither a draft nor one to calibrate, a sealed challenge's
            calibration would skip its build, or the branch cannot take the
            requested delivery.
        backends.BackendError: If no backend can be chosen for a role.
        delivery.DeliveryError: If a git or gh command fails.
    """
    pipeline.require_idle(root)
    pipeline.check_seal_branch(root, options.deliver, git_runner)
    challenge = _invocation(root, domain, question, options, environ, executor,
                            build_runner, git_runner, log)
    state = _start(challenge)
    resumed_from = state.step
    log(f'{challenge.unit.name}: {challenge.mode} mode, starting with '
        f'{state.step}')
    for round_number in range(1, options.max_rounds + 1):
        log(f'{challenge.unit.name}: round {round_number} of '
            f'{options.max_rounds}')
        try:
            _round(challenge, state)
        except pipeline.PipelineError as error:
            error.run_ids = tuple(challenge.context.run_ids)
            raise
        finally:
            _record_runs(challenge, round_number)
        if state.entry is not None or state.attested is not None:
            return _done(challenge, state, round_number, resumed_from)
    return ChallengeOutcome(sealed=False,
                            rounds=options.max_rounds,
                            run_ids=tuple(challenge.context.run_ids),
                            last_objection=state.objection,
                            resumed_from=resumed_from,
                            review_rounds=setup.review_rounds(
                                root, challenge.unit,
                                challenge.subject.review_file,
                                challenge.review_kind),
                            mode=challenge.mode)
