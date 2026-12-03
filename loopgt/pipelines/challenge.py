"""The challenge pipeline: ``auto-challenge`` drafts, reviews and seals one.

``auto_challenge`` turns one open question of a domain into a sealed
challenge (``challenges``), the way ``auto-setup`` seals a Setup, and it
resumes from the state of the repository in the same way:

*   No challenge yet: the Modeler drafts one.
*   A challenge whose JSON file does not have its form, or whose
    calibration lacks a kind it needs: the Modeler answers that.
*   A challenge whose files a completed Setup Reviewer run saw unchanged:
    with ``VERDICT: APPROVE`` it is sealed at once; with any other verdict
    the Modeler answers that review.
*   Any other challenge: its calibration is proved, then it goes to the
    Setup Reviewer as it is.

Before the Modeler's first draft, and before the first review if the
challenge exists already, a Setup Reviewer run lists the likely misreadings
of the question (``agents/prompts/misreadings.md``), from the question and
its sources alone: if the challenge has files, the run works in a fresh work
tree of HEAD without them (``seal_solutions.fresh_tree``). The list is kept
in its run's directory, ``misreadings.json``, and goes word for word to the
Modeler and to every review.

Then, round by round:

1.  The Modeler drafts or revises the challenge, if it has something to
    answer. It takes each baseline from the literature, with a citation
    that links to its source, and never from the question's bounds in
    ``frontier.md``: otherwise the question and the bound to beat would
    come from the same hand (``frontier``). It writes the calibration's
    statements (``challenges``), with a ``distinguish`` target per
    misreading, and no proof.
2.  The challenge's JSON file must have its form, with a calibration of
    every kind it needs.
3.  The audit checks the calibration. If a target is not proved, a Prover
    run proves what it can, in ``Calibration/Proof.lean``; the pipeline
    restores the challenge's files if it changed them, and audits again.
    A target still not proved goes back to the Modeler with the Prover's
    report: a false target means that the definitions or the target are
    wrong, and one too hard to prove wants a smaller instance.
4.  The Setup Reviewer, in a fresh context, compares the challenge with the
    question and each baseline with its cited source, checks that the
    calibration rules out each misreading, and ends its review with a
    verdict.
5.  On ``APPROVE``, ``seal.seal`` runs its own checks, among them the build
    of the challenge's modules and the audit of its calibration, which it
    records, and seals the challenge. On anything else, the objections go
    back to the Modeler.

The pipeline audits and seals in the repository's work tree, with the
Lean runner it was given, as ``calibrate`` does for a Setup's targets.
``seal-solutions`` audits the calibration again, in a fresh work tree with
no credentials, before it seals a solution of the challenge.

The domain's Setup must be sealed or frozen before the first round, and the
question open in the domain's register. After each round the pipeline adds
the round's runs to the domain's record of runs, ``domains/<d>/runs.json``
(``unit_runs``), which the draft commit holds.

A seal can raise the review level of results whose statements import the
challenge. After the seal the pipeline regenerates the index of the results,
``results/README.md``, if it differs from what the records generate
(``ledger``), and commits it with the seal.

No human takes part, so a sealed challenge is at review level ``agent``. A
human can raise it to ``human`` by reviewing and freezing its files
(``docs/review_modes.md``). A challenge sealed before calibrations existed
is not calibrated: the owner unseals it, and the pipeline calibrates it in
a new draft.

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
import json
import pathlib
import shutil

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import setup
from loopgt.pipelines import stall
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import unit_runs

DRAFTER_ROLE = setup.MODELER_ROLE
DEFAULT_MAX_ROUNDS = 3
# What the misreading run writes in its run's directory, and what the
# pipeline keeps there: the unit and the list.
MISREADINGS_NAME = 'misreadings.md'
MISREADINGS_RECORD = 'misreadings.json'
# What the Prover writes in its run's directory about the targets it did
# not prove.
PROVER_REPORT_NAME = 'calibration_report.md'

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
            challenge is committed as two commits, the draft and the seal,
            on a ``seal/`` branch if HEAD is on ``main``.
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
        unit: The challenge's unit.
        question: The question as the drafter and the reviewer read it: its
            label, title and the text of its ``Question`` part.
        options: Round limit, run flags and delivery.
        build_runner: Replaces Lean in tests.
        git_runner: Replaces git and gh in tests.
        assumed_by: The reductions that assume the challenge, which is then
            reviewed as it was submitted.
    """
    context: pipeline.Context
    unit: seal.Unit
    question: str
    options: ChallengeOptions
    build_runner: lean_audit.Runner
    git_runner: delivery.Runner
    assumed_by: tuple[str, ...] = ()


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
    return seal.required_files(root, unit)


def _exists(root: pathlib.Path, unit: seal.Unit) -> bool:
    return any((root / name).exists() for name in _files(root, unit))


def assumed_by(root: pathlib.Path, domain: str, question: str) -> list[str]:
    """Returns the reductions of a domain that assume a question's challenge.

    Args:
        root: Repository root.
        domain: The domain.
        question: The question's id.
    """
    found = []
    pack = root / paths.DOMAINS_DIR / domain
    for claim in domains.claim_ids(pack):
        try:
            solution = solutions.load(root, domain, claim)
        except solutions.SolutionError:
            continue
        if solution is not None and solution.assuming == question:
            found.append(claim)
    return found


def _describe_hypothesis(root: pathlib.Path, domain: str, question: str,
                         claims: list[str]) -> str:
    """Returns the hypothesis of reductions as the agents read it."""
    lean_file = challenges.lean_file(domains.load(root, domain), question)
    return (f'Conjecture `{question}`, which no register has yet. The '
            f'reductions {", ".join(claims)} assume it; its statement is '
            f'`stmt` in `{lean_file}`, as it was submitted with them. Check '
            'that it is a conjecture about the Setup that is worth stating: '
            'not false by an easy argument, not the conclusion of a reduction '
            'in other words, and not stronger than it needs to be.')


def describe_question(root: pathlib.Path, domain: str, question: str) -> str:
    """Returns the question as the agents read it.

    Args:
        root: Repository root.
        domain: The question's domain.
        question: Its id.

    Returns:
        Its label, id and title, then the text of its ``Question`` part, but
        none of its bounds. For the hypothesis of a reduction that no register
        has, what the reductions say of it.

    Raises:
        PipelineError: If the question is not open in the domain's register,
            nor the hypothesis of a reduction.
    """
    try:
        record = questions.load(root, domain).get(question)
    except questions.QuestionsError as error:
        raise pipeline.PipelineError(
            f'{questions.path(domain)}: {error}') from error
    claims = assumed_by(root, domain, question)
    if record is None and claims:
        return _describe_hypothesis(root, domain, question, claims)
    if record is None or record.get('status') != questions.OPEN:
        raise pipeline.PipelineError(f'"{question}" is not an open question in '
                                     f'{questions.path(domain)}')
    file = root / frontier.path(domain)
    text = file.read_text(encoding='utf-8') if file.is_file() else ''
    part = frontier.question_part(text, question, frontier.QUESTION_PART)
    label = questions.label(record.get('number', 0))
    return '\n\n'.join(
        [f'Question {label} (`{question}`): {record.get("title", "")}'] +
        ([part] if part else []))


def _misreadings_task(challenge: _Challenge) -> str:
    unit = challenge.unit
    parts = [
        f'Misreadings of the challenge {unit.name}',
        challenge.question,
        'This run is not a review: write no review file. List the likely '
        'misreadings of this question, as `agents/prompts/misreadings.md` '
        f'says, and write them to {MISREADINGS_NAME} in your run directory '
        '(`LOOPGT_RUN_DIR`).',
    ]
    if challenge.assumed_by:
        lean_file = challenges.lean_file(
            domains.load(challenge.context.root, unit.domain), unit.question)
        parts.append(
            f'This question is the statement `stmt` in {lean_file}, as it was '
            'submitted: read that file, and list how a reader could misread '
            'what it says about the Setup.')
    parts.append(pipeline.UNATTENDED)
    return '\n\n'.join(parts)


def _hidden(tree: pathlib.Path, unit: seal.Unit,
            keep_statement: bool) -> list[str]:
    """Lists the files of a challenge that its misreading run does not read,
    as a work tree holds them: its JSON and Lean files, its calibration and
    its proofs, and its review. The Lean file of the hypothesis of a
    reduction stays (``keep_statement``): its statement is the question."""
    domain = domains.load(tree, unit.domain)
    statement = challenges.lean_file(domain, unit.question)
    found = [
        tree / name
        for name in (*seal.required_files(tree, unit),
                     challenges.calibration_file(domain, unit.question),
                     seal.review_file(unit))
        if not (keep_statement and name == statement)
    ]
    folder = tree / challenges.calibration_proof_dir(domain, unit.question)
    if folder.is_dir():
        found += folder.rglob('*')
    return sorted(
        {path.relative_to(tree).as_posix() for path in found if path.is_file()})


def last_misreadings(root: pathlib.Path, unit: seal.Unit) -> str | None:
    """Returns the latest list of a challenge's misreadings that ``runs/``
    holds, or None."""
    latest = None
    for path in sorted((root / paths.RUNS_DIR).glob(f'*/{MISREADINGS_RECORD}')):
        record = pipeline.read_json(path)
        if record.get('unit') == unit.name and isinstance(
                record.get('misreadings'), str):
            latest = record['misreadings']
    return latest


def _list_misreadings(challenge: _Challenge) -> str:
    """Runs the misreading pass (module docstring) and keeps its list.

    Raises:
        PipelineError: If the run failed or was voided.
    """
    context, unit = challenge.context, challenge.unit
    task = _misreadings_task(challenge)
    if not _exists(context.root, unit):
        record = pipeline.run_role(context, seal.SETUP_REVIEWER_ROLE, task)
    else:
        repository = delivery.Repository(context.root, challenge.git_runner)
        with seal_solutions.fresh_tree(context.root, repository) as tree:
            for name in _hidden(tree, unit, bool(challenge.assumed_by)):
                (tree / name).unlink()
            record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                       seal.SETUP_REVIEWER_ROLE, task)
            pipeline.keep_run(tree, context.root, record.run_id)
    pipeline.require_ok(record)
    folder = context.root / paths.RUNS_DIR / record.run_id
    written = folder / MISREADINGS_NAME
    text = (written.read_text(
        encoding='utf-8').strip() if written.is_file() else '')
    if not text:
        context.log(f'{unit.name}: the misreading run listed none')
        text = 'The misreading run listed none.'
    (folder / MISREADINGS_RECORD).write_text(
        json.dumps({
            'unit': unit.name,
            'misreadings': text
        }, indent=2) + '\n',
        encoding='utf-8')
    return text


def _misreadings(challenge: _Challenge, state: _State) -> str:
    """The misreadings of the question: the last list, or a new one."""
    if state.misreadings is None:
        state.misreadings = last_misreadings(
            challenge.context.root,
            challenge.unit) or _list_misreadings(challenge)
    return state.misreadings


def _drafter_task(challenge: _Challenge, state: _State) -> str:
    unit = challenge.unit
    domain = domains.load(challenge.context.root, unit.domain)
    json_file = challenges.json_file(unit.domain, unit.question)
    lean_file = challenges.lean_file(domain, unit.question)
    calibration = challenges.calibration_file(domain, unit.question)
    if challenge.assumed_by:
        parts = [
            f'Challenge: {unit.name}',
            challenge.question,
            'Give this hypothesis its calibration, as `docs/domain_packs.md`, '
            '"Calibration of a challenge", and `agents/roles/modeler.md`, '
            '"Challenges", describe: the targets under "calibration" in '
            f'{json_file} and their statements in {calibration}. Its statement '
            f'stays as it was submitted: change nothing else in {json_file}, '
            f'and nothing in {lean_file}.',
        ]
    else:
        parts = [
            f'Challenge: {unit.name}',
            challenge.question,
            f'Draft the challenge of this open question: {json_file}, '
            f'{lean_file} and its calibration, {calibration}, as '
            '`docs/domain_packs.md`, "Challenges" and "Calibration of a '
            'challenge", and `agents/roles/modeler.md`, "Challenges", '
            'describe. If they do not exist, scaffold them with `python -m '
            f'loopgt new-challenge {unit.domain} {unit.question} --kind '
            f'{challenge.options.kind}`; choose the kind that the question '
            'needs.',
            'Take every baseline from the literature: open the source, cite it '
            'with a link in the JSON file, and define its exact value in the '
            f'Lean file. Do not take a bound from {frontier.path(unit.domain)} '
            'or from the question above: the reviewer checks each baseline '
            'against the source you cite.',
        ]
    parts.append(
        'Misreadings of the question, listed by an earlier run that did not '
        'see the challenge. Give each a "distinguish" target whose "note" '
        'names it, or say in your report why it cannot be stated from the '
        'challenge\'s definitions:\n\n' + _misreadings(challenge, state))
    parts.append('Write no proof: a Prover proves the calibration after you.')
    if state.objection:
        parts.append(
            'This is a revision round. Resolve the following, and say in your '
            'report how. Change only what the objection requires:\n' +
            state.objection)
    parts.append(f'Do not commit. {pipeline.UNATTENDED}')
    return '\n\n'.join(parts)


def _review_objection(unit: seal.Unit) -> str:
    return ('The Setup Reviewer did not approve. Resolve every item under '
            f'"Required changes" in {seal.review_file(unit)}. Items under '
            '"Suggestions" are optional.')


def _precheck(root: pathlib.Path, unit: seal.Unit) -> str:
    """Runs the non-LLM checks that need no review. Returns an objection."""
    missing = [
        name for name in _files(root, unit) if not (root / name).is_file()
    ]
    if missing:
        return f'Files of the challenge are missing: {", ".join(missing)}'
    try:
        found = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        return f'The challenge\'s JSON file does not have its form: {error}'
    problems = challenges.calibration_problems(found)
    if problems:
        return ('The challenge\'s calibration lacks what `seal` requires '
                '(docs/domain_packs.md, "Calibration of a challenge"):\n' +
                '\n'.join(f'*   {problem}' for problem in problems))
    return ''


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


def _prover_task(challenge: _Challenge, open_targets: dict[str, str]) -> str:
    unit = challenge.unit
    root = challenge.context.root
    domain = domains.load(root, unit.domain)
    targets = {
        target.theorem: target for target in
        challenges.load(root, unit.domain, unit.question).calibration or ()
    }
    lines = '\n'.join(f'*   `{name}` proves `{targets[name].statement}` '
                      f'({targets[name].kind}; now {status})'
                      for name, status in open_targets.items()
                      if name in targets)
    folder = challenges.calibration_proof_dir(domain, unit.question)
    return '\n\n'.join([
        f'Challenge: {unit.name}',
        f'Prove the calibration of the challenge {unit.name}: each theorem '
        f'below, in {folder}{challenges.CALIBRATION_PROOF}.lean, the module '
        f'{challenges.calibration_proof_module(domain, unit.question)}, in '
        'the namespace '
        f'{challenges.calibration_namespace(unit.domain, unit.question)}. '
        'Copy the header of '
        f'{challenges.calibration_file(domain, unit.question)} and import '
        f'{challenges.calibration_module(domain, unit.question)}; helper '
        f'lemmas go in the same folder ({folder}). Change no other file: the '
        'pipeline restores the challenge\'s files if you do.',
        f'Targets that are not proved yet:\n{lines}',
        'Use the three standard axioms alone: no `sorry`, no new axiom, no '
        f'native_decide. Check with `python -m loopgt audit {unit.domain}`. '
        'If a target is false, do not prove anything in its place: write why, '
        f'with the counterexample, to {PROVER_REPORT_NAME} in your run '
        'directory (`LOOPGT_RUN_DIR`), and write there too what you tried on '
        'a target you could not prove.',
        f'Do not commit. {pipeline.UNATTENDED}',
    ])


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
    if not open_targets:
        return ''
    files = {name: (root / name).read_bytes() for name in _files(root, unit)}
    record = pipeline.run_role(challenge.context, pipeline.PROVER_ROLE,
                               _prover_task(challenge, open_targets))
    pipeline.require_ok(record)
    restored = [
        name for name, data in files.items()
        if not (root / name).is_file() or (root / name).read_bytes() != data
    ]
    for name in restored:
        (root / name).write_bytes(files[name])
    if restored:
        challenge.context.log(f'{unit.name}: restored what the Prover changed: '
                              f'{", ".join(restored)}')
    state.audit, open_targets = _audit_calibration(challenge)
    if not open_targets:
        return ''
    state.audit = None
    report = root / paths.RUNS_DIR / record.run_id / PROVER_REPORT_NAME
    told = (report.read_text(
        encoding='utf-8').strip() if report.is_file() else '')
    return ('A Prover could not prove these calibration targets: ' + ', '.join(
        f'`{name}` ({status})' for name, status in open_targets.items()) +
            '. A false target means that the definitions or the target are '
            'wrong: find which, and fix it. A target that is true but too '
            'hard to prove wants one of the same kind on a smaller instance. '
            'The Prover\'s report' + (f':\n\n{told}' if told else ' is empty.'))


def _audit_table(audit: dict[str, list[str]] | None) -> str:
    """The audit of the calibration, as the reviewer reads it."""
    if not audit:
        return 'The audit has not proved the calibration.'
    return '\n'.join(['| Theorem | Status | Axioms |', '|---|---|---|'] + [
        f'| `{name}` | proved | {", ".join(axioms) or "none"} |'
        for name, axioms in audit.items()
    ])


def _review(challenge: _Challenge, state: _State) -> str:
    """Runs the Setup Reviewer and keeps a copy of its review."""
    root, unit = challenge.context.root, challenge.unit
    review_path = root / seal.review_file(unit)
    # A stale verdict must not survive a review that writes nothing.
    review_path.unlink(missing_ok=True)
    task = '\n\n'.join([
        challenge.question,
        f'Review the challenge {unit.name} of this question: its statement '
        'against the question, each baseline against the source it cites, '
        'and its calibration against the misreadings below '
        '(agents/roles/setup_reviewer.md, "Challenges").',
        'Misreadings of the question, listed by an earlier run that did not '
        'see the challenge:\n\n' + _misreadings(challenge, state),
        'The audit of the calibration, in the work tree you review:\n\n' +
        _audit_table(state.audit),
        pipeline.UNATTENDED,
    ])
    run_id = pipeline.require_ok(
        pipeline.run_role(challenge.context, seal.SETUP_REVIEWER_ROLE, task,
                          unit.name))
    if review_path.is_file():
        shutil.copyfile(review_path,
                        root / paths.RUNS_DIR / run_id / review_path.name)
    return run_id


def _start(challenge: _Challenge) -> _State:
    """Decides where an existing challenge starts."""
    root, unit = challenge.context.root, challenge.unit
    if not _exists(root, unit):
        return _State(_DRAFT)
    objection = _precheck(root, unit)
    if objection:
        return _State(_DRAFT, objection=objection)
    record = setup.last_review_run(root, unit)
    if record is None or record.get('reviewed_files') != seal.hashes(
            root, unit):
        return _State(_PROVE)
    found = seal.verdict(root / seal.review_file(unit))
    if found == seal.APPROVE:
        return _State(_SEAL, review_run=record['run_id'])
    if found is not None:
        return _State(_DRAFT, objection=_review_objection(unit), reviewed=True)
    return _State(_PROVE)


def _hypothesis_parts(root: pathlib.Path,
                      unit: seal.Unit) -> tuple[bytes | None, dict | None]:
    """What the calibration of a hypothesis must leave as it was: its Lean
    file, and its JSON file but its calibration."""
    lean_file = root / challenges.lean_file(domains.load(root, unit.domain),
                                            unit.question)
    record = pipeline.read_json(
        root / challenges.json_file(unit.domain, unit.question))
    record.pop(challenges.CALIBRATION, None)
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
    pipeline.require_ok(
        pipeline.run_role(challenge.context, DRAFTER_ROLE,
                          _drafter_task(challenge, state)))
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
        if seal.verdict(root / seal.review_file(unit)) != seal.APPROVE:
            state.step = _DRAFT
            state.objection = _review_objection(unit)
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
    """Commits the draft and the seal, then pushes as requested.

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
    review = seal.review_file(unit)
    records = unit_runs.committed_paths(f'{paths.DOMAINS_DIR}/{unit.domain}')
    proofs = freeze.expand_entries(root, [
        challenges.calibration_proof_dir(domains.load(root, unit.domain),
                                         unit.question)
    ])
    # A question's id has at most 40 characters, so a subject fits in 72.
    commits = [
        commit for commit in (
            repository.commit(
                f'Draft the challenge {unit.question}\n\nThe challenge '
                f'{unit.name}, as its agent review requires.',
                [*_files(root, unit), *proofs, *records]),
            repository.commit(
                f'Seal the challenge {unit.question}\n\nThe challenge '
                f'{unit.name}, after its agent review.', [
                    review, freeze.SEAL_NAME, ledger.INDEX_PATH, *(
                        (frontier.path(unit.domain),
                         questions.path(unit.domain)) if registered else ())
                ]),
        ) if commit
    ]
    body = (f'Sealed by `auto-challenge` after {rounds} round(s). Review '
            f'level: `{seal.AGENT}`; no human has compared the challenge with '
            'its question and its sources.\n\nRuns: '
            f'{", ".join(challenge.context.run_ids) or "none"}.')
    return delivery.publish(repository, level, branch, commits,
                            f'Seal the challenge {unit.question}', body)


def _draft_unit(root: pathlib.Path, domain: str, question: str) -> seal.Unit:
    """Returns the challenge's unit, if the pipeline may work on it.

    Raises:
        PipelineError: If the name or the domain is not valid, the Setup is a
            draft, or the challenge is not a draft.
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
    if current != seal.DRAFT:
        reason = seal.uncalibrated(root, unit.name)
        raise pipeline.PipelineError(
            f'{unit.name} is already at review level "{current}"' +
            (f', but it is not calibrated ({reason}): the owner unseals it, '
             'and the pipeline calibrates it in a new draft' if reason else ''))
    return unit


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

    Returns:
        The outcome. ``sealed`` is False if the round limit was reached;
        the challenge is then left as a draft with the last review in place,
        and ``review_rounds`` holds its reviews for the stall report.

    Raises:
        PipelineError: If an agent run fails or changes protected files, the
            Setup is a draft, the question is not open, the challenge is
            not a draft, or the branch cannot take the requested delivery.
        backends.BackendError: If no backend can be chosen for a role.
        delivery.DeliveryError: If a git or gh command fails.
    """
    pipeline.require_idle(root)
    pipeline.check_seal_branch(root, options.deliver, git_runner)
    unit = _draft_unit(root, domain, question)
    challenge = _Challenge(
        pipeline.make_context(root,
                              options.permission,
                              options.allow_unlocked,
                              environ,
                              executor,
                              log,
                              bot=options.bot,
                              roles=(DRAFTER_ROLE, seal.SETUP_REVIEWER_ROLE,
                                     pipeline.PROVER_ROLE)), unit,
        describe_question(root, domain, question), options, build_runner,
        git_runner, tuple(assumed_by(root, domain, question)))
    state = _start(challenge)
    resumed_from = state.step
    log(f'{unit.name}: starting with {state.step}')
    for round_number in range(1, options.max_rounds + 1):
        log(f'{unit.name}: round {round_number} of {options.max_rounds}')
        try:
            _round(challenge, state)
        finally:
            _record_runs(challenge, round_number)
        if state.entry is not None:
            log(f'{unit.name}: sealed on review run {state.review_run}')
            registered = bool(challenge.assumed_by) and _register(challenge)
            if registered:
                log(f'registered the question {question}')
            if ledger.update_index(root):
                log(f'regenerated {ledger.INDEX_PATH}')
            return ChallengeOutcome(sealed=True,
                                    rounds=round_number,
                                    run_ids=tuple(challenge.context.run_ids),
                                    entry=state.entry,
                                    resumed_from=resumed_from,
                                    delivered=_deliver(challenge, round_number,
                                                       registered))
    return ChallengeOutcome(sealed=False,
                            rounds=options.max_rounds,
                            run_ids=tuple(challenge.context.run_ids),
                            last_objection=state.objection,
                            resumed_from=resumed_from,
                            review_rounds=setup.review_rounds(root, unit))
