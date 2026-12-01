"""The challenge pipeline: ``auto-challenge`` drafts, reviews and seals one.

``auto_challenge`` turns one open question of a domain into a sealed
challenge (``challenges``), the way ``auto-setup`` seals a Setup, and it
resumes from the state of the repository in the same way:

*   No challenge yet: the Modeler drafts one.
*   A challenge whose JSON file does not have its form: the Modeler answers
    that.
*   A challenge whose files a completed Setup Reviewer run saw unchanged:
    with ``VERDICT: APPROVE`` it is sealed at once; with any other verdict
    the Modeler answers that review.
*   Any other challenge: it goes to the Setup Reviewer as it is.

Then, round by round:

1.  The Modeler drafts or revises the challenge, if it has something to
    answer. It takes each baseline from the literature, with a citation
    that links to its source, and never from the question's bounds in
    ``frontier.md``: otherwise the question and the bound to beat would
    come from the same hand (``frontier``).
2.  The challenge's JSON file must have its form.
3.  The Setup Reviewer, in a fresh context, compares the challenge with the
    question and each baseline with its cited source, and ends its review
    with a verdict.
4.  On ``APPROVE``, ``seal.seal`` runs its own checks, among them the build
    of the challenge's module, and seals the challenge. On anything else,
    the objections go back to the Modeler.

The domain's Setup must be sealed or frozen before the first round, and the
question open in the domain's register. After each round the pipeline adds
the round's runs to the domain's record of runs, ``domains/<d>/runs.json``
(``unit_runs``), which the draft commit holds.

A seal can raise the review level of results whose statements import the
challenge. After the seal the pipeline regenerates the index of the results,
``results/README.md``, if it differs from what the records generate
(``ledger``), and commits it with the seal.

No human takes part, so a sealed challenge is at review level ``agent``. A
human can raise it to ``human`` by reviewing and freezing its two files
(``docs/review_modes.md``).

The hypothesis of a reduction (``solutions``) arrives as a draft conjecture
challenge, in the reduction's pull request, often for a question that no
register has yet. The pipeline reviews it as it was submitted: the
reductions' proofs rest on its statement, so it drafts nothing, and a review
that asks for changes ends it. The agents read the challenge's Lean file in
place of the question's text. Once it seals such a challenge, the pipeline
registers its question: a section in ``frontier.md`` and the next number in
``questions.json``, committed with the seal.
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
from loopgt.core import solutions
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from loopgt.pipelines import stall
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import unit_runs

DRAFTER_ROLE = setup.MODELER_ROLE
DEFAULT_MAX_ROUNDS = 3

# Where the pipeline goes next.
_DRAFT = 'draft'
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
        skip_build: Seal without requiring the Lean modules to build.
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
            challenge, or a review or a failed check to answer), ``review``
            or ``seal``.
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
        step: What comes next: ``draft``, ``review`` or ``seal``.
        objection: What the Modeler must answer next, or ''.
        review_run: The approving review run, once there is one.
        entry: The ``sealed.lock`` entry, once sealed.
    """
    step: str
    objection: str = ''
    review_run: str | None = None
    entry: dict | None = None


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


def _drafter_task(challenge: _Challenge, objection: str) -> str:
    unit = challenge.unit
    files = _files(challenge.context.root, unit)
    json_file, lean_file = files[0], files[1]
    parts = [
        f'Challenge: {unit.name}',
        challenge.question,
        f'Draft the challenge of this open question: {json_file} and '
        f'{lean_file}, as `docs/domain_packs.md`, "Challenges", and '
        '`agents/roles/modeler.md`, "Challenges", describe. If they do not '
        'exist, scaffold them with `python -m loopgt new-challenge '
        f'{unit.domain} {unit.question} --kind {challenge.options.kind}`; '
        'choose the kind that the question needs.',
        'Take every baseline from the literature: open the source, cite it '
        'with a link in the JSON file, and define its exact value in the Lean '
        f'file. Do not take a bound from {frontier.path(unit.domain)} or from '
        'the question above: the reviewer checks each baseline against the '
        'source you cite.',
    ]
    if objection:
        parts.append(
            'This is a revision round. Resolve the following, and say in your '
            'report how. Change only what the objection requires:\n' +
            objection)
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
        challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        return f'The challenge\'s JSON file does not have its form: {error}'
    return ''


def _review(challenge: _Challenge) -> str:
    """Runs the Setup Reviewer and keeps a copy of its review."""
    root, unit = challenge.context.root, challenge.unit
    review_path = root / seal.review_file(unit)
    # A stale verdict must not survive a review that writes nothing.
    review_path.unlink(missing_ok=True)
    task = (f'{challenge.question}\n\nReview the challenge {unit.name} of this '
            'question: its statement against the question, and each baseline '
            'against the source it cites (agents/roles/setup_reviewer.md, '
            f'"Challenges").\n\n{pipeline.UNATTENDED}')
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
        return _State(_REVIEW)
    found = seal.verdict(root / seal.review_file(unit))
    if found == seal.APPROVE:
        return _State(_SEAL, review_run=record['run_id'])
    if found is not None:
        return _State(_DRAFT, objection=_review_objection(unit))
    return _State(_REVIEW)


def _round(challenge: _Challenge, state: _State) -> None:
    """Runs one round from ``state.step`` and updates ``state``."""
    root, unit = challenge.context.root, challenge.unit
    if state.step == _DRAFT and challenge.assumed_by:
        raise pipeline.PipelineError(
            f'{unit.name} is the hypothesis of '
            f'{", ".join(challenge.assumed_by)}, so it is reviewed as it was '
            'submitted and not drafted again: '
            f'{state.objection or "its files are missing"}')
    if state.step == _DRAFT:
        pipeline.require_ok(
            pipeline.run_role(challenge.context, DRAFTER_ROLE,
                              _drafter_task(challenge, state.objection)))
        state.objection = _precheck(root, unit)
        if state.objection:
            return
        state.step = _REVIEW
    if state.step == _REVIEW:
        state.objection = _precheck(root, unit)
        if state.objection:
            state.step = _DRAFT
            return
        state.review_run = _review(challenge)
        if seal.verdict(root / seal.review_file(unit)) != seal.APPROVE:
            state.step = _DRAFT
            state.objection = _review_objection(unit)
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
    # A question's id has at most 40 characters, so a subject fits in 72.
    commits = [
        commit for commit in (
            repository.commit(
                f'Draft the challenge {unit.question}\n\nThe challenge '
                f'{unit.name}, as its agent review requires.',
                [*_files(root, unit), *records]),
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
        raise pipeline.PipelineError(
            f'{unit.name} is already at review level "{current}"')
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
        build_runner: Replaces Lean in tests: the build that ``seal``
            requires.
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
                              roles=(DRAFTER_ROLE, seal.SETUP_REVIEWER_ROLE)),
        unit, describe_question(root, domain,
                                question), options, build_runner, git_runner,
        tuple(assumed_by(root, domain, question)))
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
