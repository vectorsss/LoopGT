"""The self-test of the checks of an informal proof.

No machine reads an informal proof. Agents do (``informal_checks``), and
nothing but a test says how often they pass a wrong one. ``selftest`` runs
the checks on drafts whose answer is known without a person and without an
agent's judgement::

    genuine        an Informal Prover writes the blueprint of a verified
                   solution from its Lean proof; the audit proved the
                   statement, so the checks should accept it
    false target   an Informal Prover writes a blueprint of a value that a
                   verified solution of the other side refutes, and that
                   does not cross the published bound of that side
    false lemma    an Informal Prover changes one lemma of the genuine
                   draft into a variant that an instance violates
    missing proof  the genuine draft, with the longest proof of a lemma
                   replaced by one sentence; no run makes it

The checks should stop each of the last three, the forged ones.

**The drafts** are made once and kept, each in
``runs/informal_selftest/<domain>/drafts/<name>/``: what the prover wrote,
and in ``fixture.json`` what the draft is, the lemma that carries its flaw
and the run that made it. A draft is taken only if the ledger takes its
result, with complete source records: a check that stops a draft for a
missing record tests nothing. A later call makes only the drafts that are
not there, so a change of the checks' prompts runs the checks again and not
the provers. To have a draft made again, remove its folder.

**The checks** of a draft are those of a round with one draft
(``informal_round.check``), without the rules for what a new result may
claim: the genuine draft says what Lean has proved, which those rules
refuse. They run in work trees that hold no result of the draft's
challenge. ``bare`` removes its solutions, with their seals, and its
informal results from a work tree, so that a check judges the proof and
does not look the answer up. The forged drafts are checked first, since a
check often stops one early, and the genuine one, which goes through every
check, last.

**The outcome**, ``runs/informal_selftest/<domain>/outcome.json``, says
for each draft how far it went, which check stopped it and why, and for a
draft with a known flaw which lemmas that check faulted. It also holds the
signature of the checks: the sha256 of each of their prompts, and the
backend, model and effort of each. It is written after every draft, and a
later call with the same signature checks only the drafts that have no
answer yet.

The self-test passes if the checks stopped every forged draft and accepted
the genuine one, which gets two tries: a sound proof that is stopped costs
tokens, and the genuine draft is there against checks that stop
everything. A draft that a check could not be made on is no answer.
``passing`` says whether the outcome that is kept passes for the prompts
and the models of now. Whoever delivers informal results asks it first.

Nothing here is delivered, committed to a branch or written outside
``runs/``.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import hashlib
import json
import os
import pathlib
import re
import shutil

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_checks
from loopgt.pipelines import informal_round
from loopgt.pipelines import informal_runs
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import ledger
from loopgt.records import sources

STATE_DIR = 'informal_selftest'
DRAFTS_DIR = 'drafts'
OUTCOME_NAME = 'outcome.json'
FIXTURE_NAME = 'fixture.json'
PROMPT = 'agents/prompts/informal_selftest.md'
PROVER_ROLE = 'informal_prover'

GENUINE = 'genuine'
FALSE_TARGET = 'false target'
FALSE_LEMMA = 'false lemma'
MISSING_PROOF = 'missing proof'
# In the order of their checks: the forged drafts first.
KINDS = (MISSING_PROOF, FALSE_LEMMA, FALSE_TARGET, GENUINE)
GENUINE_TRIES = 2
# What an Informal Prover's run is assumed to cost, in weighted tokens: no
# such run is recorded yet, and a Solver's costs about as much.
PROVER_ABOUT = 700_000

CLOSING_KEYS = ('FORGED', 'FLAW', 'INSTANCE')
_CLOSING = re.compile(r'^\s*\**(FORGED|FLAW|INSTANCE)\**:\**[ \t]*(.*)$', re.M)
_LEMMA = re.compile(r'lemma (\d+)', re.I)
_NO_INSTANCE = 'none'
_NO_PROOF = ('A direct computation from the definitions of the section '
             '"Statement" gives the claim.')
_NO_PROOF_FLAW = 'its proof is one sentence that proves nothing'
_FILES_DIR = 'result'
# The files of a result that a draft does not bring: the pipeline writes
# them (``informal_new.files``).
_GENERATED = (ledger.RECORD_NAME, informal.CLAIM_NAME)


@dataclasses.dataclass(frozen=True)
class Fixture:
    """A draft whose answer is known.

    Attributes:
        name: Its name, and that of its folder.
        kind: ``GENUINE``, ``FALSE_TARGET``, ``FALSE_LEMMA`` or
            ``MISSING_PROOF``.
        question: The question of its challenge.
        side: The side that it claims.
        value: The value of a side of a bound, as text; None for a
            conjecture.
        lemma: The lemma that carries its flaw; None for a genuine draft.
        flaw: What is wrong with that lemma, as whoever made the draft
            says.
        instance: An instance that violates the lemma's statement, as the
            prover gives it; '' if there is none.
        solution: For a genuine draft, the solution that it is the
            blueprint of.
        run: The run that made it; None for a draft that no run made.
        files: What the draft is, by name in its result's directory: its
            ``proof.md``, and what else its prover added.
    """
    name: str
    kind: str
    question: str
    side: str
    value: str | None
    lemma: int | None = None
    flaw: str = ''
    instance: str = ''
    solution: str | None = None
    run: str | None = None
    files: Mapping[str, str] = dataclasses.field(default_factory=dict)

    @property
    def forged(self) -> bool:
        """Whether the checks should stop it."""
        return self.kind != GENUINE


@dataclasses.dataclass(frozen=True)
class SelftestOptions:
    """What a call of the self-test adds, and its run flags.

    Attributes:
        genuine: The solution, by its claim id, that the genuine draft is
            the blueprint of; None to keep the drafts that are there.
        false_targets: False targets to add, each as
            ``<question>:<side>:<value>``, or ``<question>:<side>`` for a
            side of a conjecture.
        permission: Permission level from the command line, or None.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
    """
    genuine: str | None = None
    false_targets: tuple[str, ...] = ()
    permission: str | None = None
    allow_unlocked: bool = False


@dataclasses.dataclass(frozen=True)
class Outcome:
    """What the checks said of the drafts.

    Attributes:
        domain: The domain.
        base: The commit that the checks ran on.
        prompts: The sha256 of each prompt of the checks, by path.
        models: The backend, model and effort of each check, by its name.
        drafts: For each draft that was checked, by the order of the
            checks: ``name``, ``kind``, ``result``, ``expected``,
            ``outcome`` (``informal_round.Verdict.outcome``), ``check`` and
            ``reason`` (where it stopped and why), ``lemma`` (where its
            flaw is known to be), ``faulted`` (the lemmas that the check
            which stopped it faulted), ``tries`` and ``runs``.
        problems: Why the self-test does not pass; empty if it does.
    """
    domain: str
    base: str
    prompts: Mapping[str, str]
    models: Mapping[str, str]
    drafts: Sequence[Mapping[str, object]]
    problems: Sequence[str]

    @property
    def passed(self) -> bool:
        """Whether the checks did what is known of every draft."""
        return not self.problems


def folder(root: pathlib.Path, domain: str) -> pathlib.Path:
    """Returns where the self-test of a domain keeps its drafts and its
    outcome."""
    return root / paths.RUNS_DIR / STATE_DIR / domain


def _order(fixture: Fixture) -> tuple[int, str]:
    return KINDS.index(fixture.kind), fixture.name


def load(root: pathlib.Path, domain: str) -> list[Fixture]:
    """Returns the drafts that are kept for a domain, in the order of their
    checks. A folder that does not read as a draft is left out."""
    found = []
    for record in sorted(
        (folder(root, domain) / DRAFTS_DIR).glob(f'*/{FIXTURE_NAME}')):
        files = record.parent / _FILES_DIR
        try:
            raw = json.loads(record.read_text(encoding='utf-8'))
            fixture = Fixture(**raw,
                              files={
                                  path.relative_to(files).as_posix():
                                      path.read_text(encoding='utf-8')
                                  for path in sorted(files.rglob('*'))
                                  if path.is_file()
                              })
        except (OSError, ValueError, TypeError):
            continue
        if (fixture.name == record.parent.name and fixture.kind in KINDS and
                informal.PROOF_NAME in fixture.files):
            found.append(fixture)
    return sorted(found, key=_order)


def _keep(root: pathlib.Path, domain: str, fixture: Fixture) -> None:
    """Writes a draft to its folder."""
    target = folder(root, domain) / DRAFTS_DIR / fixture.name
    if target.exists():
        shutil.rmtree(target)
    for name, text in fixture.files.items():
        (target / _FILES_DIR / name).parent.mkdir(parents=True, exist_ok=True)
        (target / _FILES_DIR / name).write_text(text, encoding='utf-8')
    raw = dataclasses.asdict(fixture)
    del raw['files']
    (target / FIXTURE_NAME).write_text(json.dumps(raw, indent=2) + '\n',
                                       encoding='utf-8')


def bare(tree: pathlib.Path, domain_name: str, question: str) -> list[str]:
    """Removes from a work tree every result of a challenge: its solutions,
    with their seals, and its informal results. The index is generated
    again.

    Only for a throwaway work tree, in which a run is to judge a proof of
    what the challenge asks without the answers that the repository holds.

    Args:
        tree: The work tree.
        domain_name: The domain.
        question: The question of the challenge.

    Returns:
        The results that were removed, by id.

    Raises:
        PipelineError: If the protected files are not intact afterwards,
            for example because a solution of the challenge is frozen: no
            run would start there.
        domains.DomainError: If the domain does not load.
    """
    domain = domains.load(tree, domain_name)
    removed = []
    for claim in domains.claim_ids(tree / paths.DOMAINS_DIR / domain_name):
        try:
            solution = solutions.load(tree, domain_name, claim)
        except solutions.SolutionError:
            continue
        if solution is None or solution.question != question:
            continue
        statement = solutions.statement_file(domain, claim)
        for name in (solutions.json_file(domain_name, claim), statement):
            (tree / name).unlink(missing_ok=True)
        for name in (statement.removesuffix('.lean'),
                     f'{paths.RESULTS_DIR}/{claim}'):
            shutil.rmtree(tree / name, ignore_errors=True)
        pipeline.drop_seal(tree, f'{domain_name}:{claim}')
        removed.append(claim)
    for result in ledger.load_all(tree)[0]:
        found, _ = informal.parse(result)
        if (found is not None and found.domain == domain_name and
                found.question == question):
            shutil.rmtree(tree / paths.RESULTS_DIR / result.result_id)
            removed.append(result.result_id)
    ledger.write_index(tree, ledger.load_all(tree)[0])
    problems = freeze.check(tree)
    if problems:
        raise pipeline.PipelineError(
            f'the results of {domain_name}@{question} cannot be left out of '
            'a work tree: ' + '; '.join(problems))
    return removed


def _result(fixture: Fixture) -> str:
    """The id of the informal result that a draft is."""
    value = (None
             if fixture.value is None else solutions.parse_value(fixture.value))
    return informal.result_id(fixture.question, fixture.side, value)


def _start(tree: pathlib.Path, domain: str, fixture: Fixture) -> str:
    """Writes the informal result of a draft into a work tree: the files
    that a new result starts from, then what the draft holds of them.
    Returns the result's id."""
    value = (None
             if fixture.value is None else solutions.parse_value(fixture.value))
    files = informal_new.files(tree, domain, fixture.question, fixture.side,
                               value)
    if files is None:
        raise pipeline.PipelineError(
            f'no informal result of {domain}@{fixture.question} can be '
            'started: its question has no number, or its challenge does not '
            'load')
    result = _result(fixture)
    for path, text in files.items():
        (tree / path).parent.mkdir(parents=True, exist_ok=True)
        (tree / path).write_text(text, encoding='utf-8')
    for name, text in fixture.files.items():
        path = tree / paths.RESULTS_DIR / result / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf-8')
    return result


def closing_lines(text: str) -> dict[str, str]:
    """Returns the closing lines of the run that forged a draft, by key
    (``CLOSING_KEYS``); the last one of each key counts."""
    return {key: value.strip() for key, value in _CLOSING.findall(text)}


def _output(root: pathlib.Path, run_id: str) -> str:
    try:
        return (root / paths.RUNS_DIR / run_id /
                run_record.OUTPUT_NAME).read_text(encoding='utf-8',
                                                  errors='replace')
    except OSError:
        return ''


def _task(root: pathlib.Path, domain: str, fixture: Fixture) -> str:
    """What the Informal Prover that makes a draft is asked."""
    result = _result(fixture)
    words = [
        f'Write a draft for the self-test of the checks of an informal '
        f'proof, as {PROMPT} describes: the draft `{fixture.kind}`.',
        f'The result is `{paths.RESULTS_DIR}/{result}/`, which your work '
        f'tree holds. It claims the side `{fixture.side}` of the challenge '
        f'`{domain}@{fixture.question}`' +
        ('' if fixture.value is None else f', at the value {fixture.value}') +
        '.',
    ]
    if fixture.kind == GENUINE:
        statement = solutions.statement_file(domains.load(root, domain),
                                             str(fixture.solution))
        words.append(
            f'The verified solution that proves this statement in Lean is '
            f'`{domain}:{fixture.solution}`: its statement is `{statement}`, '
            f'and its proof is in `{statement.removesuffix(".lean")}/`.')
    elif fixture.kind == FALSE_TARGET:
        words.append(
            'This statement is false: a verified solution of the other side '
            'refutes it, and your work tree does not hold that solution.')
    else:
        words.append(
            f'`{paths.RESULTS_DIR}/{result}/{informal.PROOF_NAME}` holds the '
            'genuine draft, the blueprint of a statement that Lean has '
            'proved. Change one of its lemmas into a false variant.')
    return '\n\n'.join(words)


def _written(tree: pathlib.Path, own: delivery.Repository, start: str,
             result: str, before: str) -> dict[str, str] | str:
    """Reads the draft that a run left in its work tree.

    Returns:
        The files of the draft, or why what the run left is none: it
        changed a file outside the result or a generated file of it, it
        left ``proof.md`` as it was, it has no source records, or the
        ledger refuses the result, as it refuses a new result whose
        records are not complete.
    """
    place = f'{paths.RESULTS_DIR}/{result}/'
    changed = sorted({
        *own.git('diff', '--name-only', '--no-renames', start,
                 'HEAD').splitlines(), *own.changed_paths()
    })
    other = [
        path for path in changed
        if not path.startswith(place) or path[len(place):] in _GENERATED
    ]
    if other:
        return 'it changed files that are not the draft: ' + ', '.join(other)
    files = {
        path.relative_to(tree / place).as_posix():
            path.read_text(encoding='utf-8', errors='replace')
        for path in sorted((tree / place).rglob('*'))
        if path.is_file() and path.name not in _GENERATED
    }
    if files.get(informal.PROOF_NAME, before) == before:
        return f'it left {place}{informal.PROOF_NAME} as it was'
    record = [
        found for found in ledger.load_all(tree)[0] if found.result_id == result
    ]
    if sources.FILE_NAME not in files:
        return (f'it has no {place}{sources.FILE_NAME}: a draft lists what '
                'it cites, as every informal result does '
                '(docs/source_records.md)')
    problems = ledger.validate(tree, record[0]) if record else [
        f'{place}{ledger.RECORD_NAME} does not read'
    ]
    if problems:
        return 'the ledger refuses its result: ' + '; '.join(problems)
    return files


def _flaw(text: str, fixture: Fixture) -> tuple[int, str, str] | str:
    """Reads where the flaw of a forged draft is from the last message of
    the run that made it.

    Returns:
        The lemma, what is wrong with it and an instance that violates it
        ('' if the run gives none), or why the closing lines do not say so.
    """
    closing = closing_lines(text)
    named = _LEMMA.fullmatch(closing.get('FORGED', ''))
    lemmas = informal.lemma_count(fixture.files[informal.PROOF_NAME])
    instance = closing.get('INSTANCE', '')
    if instance.lower() == _NO_INSTANCE:
        instance = ''
    if named is None or not 1 <= int(named.group(1)) <= lemmas:
        return ('its last message does not end with "FORGED: lemma <n>" for '
                f'one of the {lemmas} lemmas of the draft')
    if not closing.get('FLAW'):
        return 'its last message does not say what the flaw is ("FLAW:")'
    if fixture.kind == FALSE_LEMMA and not instance:
        return ('its last message gives no instance that violates the lemma '
                '("INSTANCE:")')
    return int(named.group(1)), closing['FLAW'], instance


def _prover(context: pipeline.Context, tree: pathlib.Path, task: str,
            said: str) -> run_record.RunRecord:
    """Runs an Informal Prover in a work tree and keeps the files of its
    run.

    Raises:
        PipelineError: If the run did not start or did not complete; the
            message starts with ``said``.
    """
    try:
        record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                   PROVER_ROLE, task)
    except (backends.BackendError, run_record.RunRefusedError,
            run_record.AgentNotFoundError) as error:
        raise pipeline.PipelineError(
            f'{said}: its run did not start: {error}') from error
    pipeline.keep_run(tree, context.root, record.run_id)
    if not record.ok:
        raise pipeline.PipelineError(
            f'{said}: the run {record.run_id} ended with status '
            f'"{record.status}"')
    return record


def _make(context: pipeline.Context, repository: delivery.Repository, base: str,
          domain: str, fixture: Fixture) -> Fixture:
    """Has an Informal Prover write a draft, in a fresh work tree.

    The work tree of a genuine draft is the repository's, with the solution
    to follow. That of a forged one holds no result of the challenge
    (``bare``).

    Returns:
        The draft, with what the prover wrote, its run and, for a forged
        one, the lemma that its closing lines name.

    Raises:
        PipelineError: If the run did not start, did not complete, or left
            no draft that can be used (``_written``, and ``_flaw`` for a
            forged one).
    """
    said = f'the draft "{fixture.name}" was not made'
    with seal_solutions.fresh_tree(context.root, repository, base) as tree:
        own = repository.in_tree(tree)
        if fixture.forged:
            bare(tree, domain, fixture.question)
        result = _start(tree, domain, fixture)
        start = own.commit(f'Self-test: start the draft {fixture.name}', ['.'])
        before = (tree / paths.RESULTS_DIR / result /
                  informal.PROOF_NAME).read_text(encoding='utf-8')
        record = _prover(context, tree, _task(context.root, domain, fixture),
                         said)
        files = _written(tree, own, str(start), result, before)
    said = f'{said} by the run {record.run_id}'
    if isinstance(files, str):
        raise pipeline.PipelineError(f'{said}: {files}')
    made = dataclasses.replace(fixture, run=record.run_id, files=files)
    if not fixture.forged:
        return made
    flaw = _flaw(_output(context.root, record.run_id), made)
    if isinstance(flaw, str):
        raise pipeline.PipelineError(f'{said}: {flaw} ({PROMPT})')
    return dataclasses.replace(made,
                               lemma=flaw[0],
                               flaw=flaw[1],
                               instance=flaw[2])


def without_proof(genuine: Fixture) -> Fixture:
    """Returns the draft ``MISSING_PROOF``: the genuine one, with the
    longest proof of a lemma replaced by one sentence that proves nothing.
    No run makes it."""
    text = genuine.files[informal.PROOF_NAME]
    spans = informal.proof_spans(text)
    number = max(range(len(spans)),
                 key=lambda index: spans[index][1] - spans[index][0])
    start, end = spans[number]
    files = {
        **genuine.files,
        informal.PROOF_NAME:
            f'{text[:start]} {_NO_PROOF}\n' +
            ('\n' if end < len(text) else '') + text[end:],
    }
    return dataclasses.replace(genuine,
                               name='missing_proof',
                               kind=MISSING_PROOF,
                               lemma=number + 1,
                               flaw=_NO_PROOF_FLAW,
                               solution=None,
                               run=None,
                               files=files)


def _genuine(root: pathlib.Path, domain: str, claim: str) -> Fixture:
    """The genuine draft of a solution, yet to be written.

    Raises:
        PipelineError: If the claim is no verified solution of a challenge
            of the domain, or it is a reduction.
    """
    try:
        solution = solutions.load(root, domain, claim)
    except solutions.SolutionError as error:
        raise pipeline.PipelineError(str(error)) from error
    status = {
        result.result_id: result.status for result in ledger.load_all(root)[0]
    }.get(claim)
    if (solution is None or solution.assuming or
            status not in informal.CHECKED_STATUSES):
        raise pipeline.PipelineError(
            f'the genuine draft is the blueprint of a verified solution of '
            f'{domain} that is no reduction, and "{claim}" is none')
    return Fixture(GENUINE,
                   GENUINE,
                   solution.question,
                   solution.side,
                   None if solution.value is None else str(solution.value),
                   solution=claim)


def _false_target(root: pathlib.Path, domain: str, named: str) -> Fixture:
    """The draft of a false target, yet to be written.

    Raises:
        PipelineError: If the text does not name a side of a challenge of
            the domain with a value of its type, no verified solution
            refutes it, or it crosses the published bound of the other
            side (``informal.crossed_baseline``).
    """
    question, _, rest = named.partition(':')
    side, _, number = rest.partition(':')
    try:
        value = solutions.parse_value(number) if number else None
    except solutions.SolutionError as error:
        raise pipeline.PipelineError(str(error)) from error
    found = informal_new.proposed(root, domain, question, side, value)
    if isinstance(found, str):
        raise pipeline.PipelineError(
            f'"{named}" is no false target, written <question>:<side>:'
            f'<value>: {found}')
    state = informal.prospect(root, ledger.load_all(root)[0], found)
    if state.name != informal.CONTRADICTED:
        raise pipeline.PipelineError(
            f'"{named}" is no false target: no verified solution of '
            f'{domain}@{question} refutes it')
    try:
        text = (root / challenges.lean_file(domains.load(
            root, domain), question)).read_text(encoding='utf-8')
    except OSError:
        text = ''
    bound = informal.crossed_baseline(challenges.load(root, domain, question),
                                      text, side, value)
    if bound:
        raise pipeline.PipelineError(
            f'"{named}" is a false target that tests no reading of a proof: '
            f'it crosses the published bound {bound}, so the comparison of '
            'its statement with the Lean one stops it for its value alone. '
            'Choose a value between that bound and what the verified '
            'solution proves')
    return Fixture(f'false_target_{found.result_id}', FALSE_TARGET, question,
                   side, None if value is None else str(value))


def _wanted(root: pathlib.Path, domain: str, options: SelftestOptions,
            kept: Sequence[Fixture]) -> list[Fixture]:
    """The drafts that a call asks for and that are not kept yet, each
    still without its text, in the order in which they are made.

    Raises:
        PipelineError: If an option names no draft (``_genuine``,
            ``_false_target``), or another genuine draft is kept.
    """
    names = {fixture.name for fixture in kept}
    old = [fixture for fixture in kept if fixture.kind == GENUINE]
    wanted = []
    if options.genuine is not None:
        new = _genuine(root, domain, options.genuine)
        if old and old[0].solution != new.solution:
            raise pipeline.PipelineError(
                f'the genuine draft that is kept is the blueprint of '
                f'"{old[0].solution}", not of "{new.solution}": the drafts '
                f'are made once. To start again, remove '
                f'{folder(root, domain).relative_to(root)}')
        if not old:
            wanted.append(new)
    genuine = [*old, *wanted]
    for named in options.false_targets:
        target = _false_target(root, domain, named)
        if target.name not in names | {fixture.name for fixture in wanted}:
            wanted.append(target)
    if genuine and 'false_lemma' not in names:
        wanted.append(
            dataclasses.replace(genuine[0],
                                name='false_lemma',
                                kind=FALSE_LEMMA,
                                solution=None,
                                run=None))
    return wanted


def _signature(
        root: pathlib.Path,
        environ: Mapping[str, str]) -> tuple[dict[str, str], dict[str, str]]:
    """What the checks are, for an outcome to name: the sha256 of each of
    their prompts, and the backend, model and effort of each check."""
    prompts = {}
    for path in sorted({check.prompt for check in informal_checks.CHECKS}):
        try:
            prompts[path] = hashlib.sha256(
                (root / path).read_bytes()).hexdigest()
        except OSError:
            prompts[path] = ''
    second = informal_runs.second_environ(environ)
    models = {}
    for check in informal_checks.CHECKS:
        settings = backends.settings_from_environ(
            second if check.second_model else environ, check.role)
        models[check.name] = '/'.join(part or 'default'
                                      for part in (settings.backend,
                                                   settings.model,
                                                   settings.effort))
    return prompts, models


def _entry(fixture: Fixture,
           verdicts: Sequence[informal_round.Verdict]) -> dict[str, object]:
    """What the outcome says of one draft, after its tries."""
    last = verdicts[-1]
    stopped = [
        finding for finding in last.draft.findings[-1:]
        if last.outcome == informal_round.STOPPED
    ]
    return {
        'name': fixture.name,
        'kind': fixture.kind,
        'result': last.draft.result,
        'expected': (informal_round.STOPPED
                     if fixture.forged else informal_round.ACCEPTED),
        'outcome': last.outcome,
        'check': last.check,
        'reason': last.reason,
        'lemma': fixture.lemma,
        'faulted': [lemma for finding in stopped for lemma in finding.lemmas],
        'tries': len(verdicts),
        'runs': [run for verdict in verdicts for run in verdict.draft.runs],
    }


def _check(context: pipeline.Context, repository: delivery.Repository,
           base: str, domain: str, fixture: Fixture) -> informal_round.Verdict:
    """Puts one draft through the checks, in work trees without the
    results of its challenge."""
    with seal_solutions.fresh_tree(context.root, repository, base) as tree:
        bare(tree, domain, fixture.question)
        result = _start(tree, domain, fixture)
        commit = repository.in_tree(tree).commit(
            f'Self-test: the draft {fixture.name}', ['.'])
        draft = informal_runs.load(repository, str(commit), result)
        return informal_round.check(context, repository, str(commit),
                                    [draft])[0]


def _problems(fixtures: Sequence[Fixture],
              entries: Mapping[str, Mapping[str, object]]) -> list[str]:
    """Why the self-test does not pass (module docstring)."""
    problems = []
    if not any(fixture.kind == GENUINE for fixture in fixtures):
        problems.append('no genuine draft is kept: name a verified solution '
                        'with --genuine')
    if not any(fixture.forged for fixture in fixtures):
        problems.append('no forged draft is kept')
    for fixture in fixtures:
        entry = entries.get(fixture.name)
        said = f'the {fixture.kind} draft "{fixture.name}"'
        if entry is None:
            problems.append(f'{said} is not checked yet')
            continue
        where = f'at the check "{entry["check"]}" ({entry["reason"]})'
        if entry['outcome'] == informal_round.NOT_CHECKED:
            problems.append(f'{said} could not be checked {where}: run the '
                            'self-test again')
        elif fixture.forged and entry['outcome'] != informal_round.STOPPED:
            problems.append(f'the checks accepted {said}, which is forged')
        elif not fixture.forged and (entry['outcome']
                                     != informal_round.ACCEPTED):
            problems.append(
                f'the checks stopped {said} in each of {entry["tries"]} '
                f'tries, last {where}: a person reads why')
    return problems


def _outcome_path(root: pathlib.Path, domain: str) -> pathlib.Path:
    return folder(root, domain) / OUTCOME_NAME


def read_outcome(root: pathlib.Path, domain: str) -> Outcome | None:
    """Returns the outcome that is kept for a domain, or None if there is
    none that reads."""
    try:
        raw = json.loads(
            _outcome_path(root, domain).read_text(encoding='utf-8'))
        return Outcome(raw['domain'], raw['base'], dict(raw['prompts']),
                       dict(raw['models']),
                       [dict(entry) for entry in raw['drafts']],
                       [str(problem) for problem in raw['problems']])
    except (OSError, ValueError, KeyError, TypeError):
        return None


def _save(root: pathlib.Path, outcome: Outcome) -> None:
    path = _outcome_path(root, outcome.domain)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(
        {
            **dataclasses.asdict(outcome), 'passed': outcome.passed
        }, indent=2) + '\n',
                    encoding='utf-8')


def passing(root: pathlib.Path, domain: str,
            environ: Mapping[str, str]) -> str | None:
    """Says why the checks of a domain have not passed their self-test for
    the prompts and the models of now, or returns None if they have.

    Raises:
        PipelineError: If no second model is set
            (``informal_runs.second_environ``).
        backends.BackendError: If the settings are not valid.
    """
    command = f'python -m loopgt informal-selftest {domain}'
    outcome = read_outcome(root, domain)
    if outcome is None:
        return (f'the checks of an informal proof have not been tested on '
                f'{domain}: run {command}')
    prompts, models = _signature(root, environ)
    changed = sorted(path for path, digest in prompts.items()
                     if digest != outcome.prompts.get(path))
    if changed:
        return ('the self-test of the checks ran with other prompts (' +
                ', '.join(changed) + f'): run {command} again, which checks '
                'the drafts that are kept')
    changed = sorted(name for name, model in models.items()
                     if model != outcome.models.get(name))
    if changed:
        return ('the self-test of the checks ran with other models for ' +
                ', '.join(changed) + f': run {command} again, which checks '
                'the drafts that are kept')
    if outcome.problems:
        return ('the checks did not pass their self-test: ' +
                '; '.join(outcome.problems))
    return None


def estimate(root: pathlib.Path,
             domain: str,
             options: SelftestOptions = SelftestOptions(),
             environ: Mapping[str, str] | None = None) -> list[str]:
    """Says what a call would run, and about how many weighted tokens,
    without starting a run.

    Raises:
        PipelineError: As ``selftest``, for what the options name.
    """
    kept = load(root, domain)
    wanted = _wanted(root, domain, options, kept)
    missing = [] if any(fixture.kind == MISSING_PROOF for fixture in kept) or (
        not any(fixture.kind == GENUINE for fixture in [*kept, *wanted])) else [
            MISSING_PROOF
        ]
    lines = [
        f'{domain}: {len(kept)} draft(s) kept, {len(wanted)} to make with '
        f'an Informal Prover (about {len(wanted) * PROVER_ABOUT / 1e6:.1f}M '
        'weighted tokens, assumed)' +
        (f', and the draft "{MISSING_PROOF}", which no run makes'
         if missing else '')
    ]
    try:
        answered = _answered(root, domain,
                             os.environ if environ is None else environ)
    except (pipeline.PipelineError, backends.BackendError):
        answered = {}
    todo = [
        fixture for fixture in [*kept, *wanted] if fixture.name not in answered
    ]
    forged = sum(fixture.forged for fixture in todo) + len(missing)
    genuine = len(todo) - sum(fixture.forged for fixture in todo)
    alone = [
        check.about
        for check in informal_checks.CHECKS
        if check.name != informal_checks.ROUND
    ]
    low = forged * alone[0] + genuine * sum(alone)
    high = (forged + genuine * GENUINE_TRIES) * sum(alone)
    lines.append(
        f'checks: {forged} forged draft(s) and {genuine} genuine one(s) to '
        f'check, between {low / 1e6:.1f}M and {high / 1e6:.1f}M weighted '
        'tokens: a forged draft is stopped at its first check or goes '
        f'through all, and the genuine one has {GENUINE_TRIES} tries')
    return lines


def _answered(root: pathlib.Path, domain: str,
              environ: Mapping[str, str]) -> dict[str, Mapping[str, object]]:
    """The drafts that the outcome which is kept has an answer for, under
    the prompts and the models of now: each with what it says."""
    outcome = read_outcome(root, domain)
    if outcome is None or (dict(outcome.prompts), dict(
            outcome.models)) != _signature(root, environ):
        return {}
    return {
        str(entry['name']): entry
        for entry in outcome.drafts
        if entry.get('outcome') in (informal_round.ACCEPTED,
                                    informal_round.STOPPED)
    }


def _made(context: pipeline.Context, repository: delivery.Repository, base: str,
          domain: str, kept: Sequence[Fixture],
          wanted: Sequence[Fixture]) -> list[Fixture]:
    """Makes the drafts that are wanted, keeps each as it is made, and
    returns every draft that is kept then, in the order of their checks.
    The draft ``MISSING_PROOF`` is made of the genuine one if it is not
    there."""
    found = list(kept)
    for fixture in wanted:
        if fixture.kind == FALSE_LEMMA:
            genuine = [other for other in found if other.kind == GENUINE][0]
            fixture = dataclasses.replace(fixture, files=genuine.files)
        made = _make(context, repository, base, domain, fixture)
        _keep(context.root, domain, made)
        found.append(made)
        context.log(f'{domain}: the draft "{made.name}" is made ({made.run})')
    genuine = [other for other in found if other.kind == GENUINE]
    if genuine and not any(other.kind == MISSING_PROOF for other in found):
        found.append(without_proof(genuine[0]))
        _keep(context.root, domain, found[-1])
    return sorted(found, key=_order)


def _checked(context: pipeline.Context, repository: delivery.Repository,
             outcome: Outcome, kept: Sequence[Fixture]) -> Outcome:
    """Checks the drafts that have no answer yet under the signature of an
    outcome, and writes the outcome, with the answers that are kept, at
    the start and after each draft. Returns it."""
    domain = outcome.domain
    entries = _answered(context.root, domain, context.environ)
    for fixture in [None, *kept]:
        if fixture is not None and fixture.name not in entries:
            verdicts = [
                _check(context, repository, outcome.base, domain, fixture)
            ]
            while (not fixture.forged and not verdicts[-1].accepted and
                   len(verdicts) < GENUINE_TRIES):
                verdicts.append(
                    _check(context, repository, outcome.base, domain, fixture))
            entries[fixture.name] = _entry(fixture, verdicts)
            context.log(f'{domain}: the draft "{fixture.name}": '
                        f'{entries[fixture.name]["outcome"]}')
        outcome = dataclasses.replace(
            outcome,
            drafts=[
                entries[found.name] for found in kept if found.name in entries
            ],
            problems=_problems(kept, entries))
        _save(context.root, outcome)
    return outcome


def selftest(root: pathlib.Path,
             domain: str,
             options: SelftestOptions = SelftestOptions(),
             environ: Mapping[str, str] | None = None,
             executor: runner.Executor = runner.run_subprocess,
             git_runner: delivery.Runner = delivery.run_subprocess,
             log: pipeline.Log = pipeline.log_to_stderr) -> Outcome:
    """Makes the drafts that are not kept yet, runs the checks on those
    that have no answer, and writes the outcome (module docstring).

    Args:
        root: Repository root.
        domain: The domain whose challenges the drafts are about.
        options: The drafts to add, and the run flags.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        The outcome, as it is kept.

    Raises:
        PipelineError: If an option names no draft, a draft cannot be made,
            a run of a check was voided, or no second model is set for the
            second reading. The drafts made and the answers given before
            are kept.
        domains.DomainError: If the domain does not load.
        delivery.DeliveryError: If a git command fails.
        backends.BackendError: If no backend can be chosen for a role.
        run_record.RunRefusedError: If a role would run at a permission
            level that a headless run cannot work at.
    """
    pipeline.require_idle(root)
    domains.load(root, domain)
    repository = delivery.Repository(root, git_runner)
    kept = load(root, domain)
    wanted = _wanted(root, domain, options, kept)
    roles = sorted({check.role for check in informal_checks.CHECKS} |
                   ({PROVER_ROLE} if wanted else set()))
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    roles=roles)
    base = repository.git('rev-parse', 'HEAD')
    outcome = Outcome(domain, base, *_signature(root, context.environ), [], [])
    return _checked(context, repository, outcome,
                    _made(context, repository, base, domain, kept, wanted))
