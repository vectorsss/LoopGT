"""``auto-solve --informal``: Informal Provers on one challenge, delivered
as informal results.

``python -m loopgt auto-solve <question> --informal`` runs the rounds of
``informal_solve`` on one sealed or frozen, calibrated challenge, from
``main``, and delivers each draft that the checks accepted as the pull
request of an informal result (``docs/review_modes.md``, "Informal
results"). It seals nothing, as nothing seals an informal result. It starts
agents and writes records of runs, so it refuses to run inside an agent's
run.

Delivery
========

An accepted draft waits on its prover's branch, one commit on its base, and
what its checks wrote waits in ``runs/`` (``informal_solve.kept_path``).
Its delivery writes the branch of the result, ``agent/informal-<question>-
<side>-<value>``, from that base, in a work tree of its own, as the two
commits that the gate asks of a result with its review
(``ci/gate/review_gate.py``):

1.  The research: the prover's files as they are; in the record, the
    prover's run as ``research_run``; and what the numerical test wrote,
    ``evidence.md`` and its certificates.
2.  The review: the reports of the other checks, ``review.md`` among them,
    and what the pipeline records from them, with no agent:

    *   ``result.json``: ``review_verdict`` and ``review_significance``,
        the closing lines of ``review.md``; ``review_run``, the run that
        wrote it; ``unverified_sources``, the sources that the review
        lists so (``claim_review.unverified_sources``);
    *   ``sources.json``: the records that the review gives of sources
        without one, appended (``review_sources``);
    *   ``summary.md``: what the result proves, who checked it, and a row
        for each check: its report, its run and its closing lines;
    *   ``runs.json`` and ``runs/``: the prover's run, the runs that it
        started and the runs of the checks, with their published files
        (``unit_runs``).

The prover's branch is then deleted, and the attempts' file
(``informal_solve.state_path``) names the result's branch and its two
commits, so a later call writes no result twice: it goes on from there, as
far as its ``deliver`` says. ``none`` leaves each accepted draft on its
prover's branch; ``commit`` writes the results' branches; ``push`` also
pushes each; ``pr`` also opens a pull request of each against ``main``.

What is not delivered
=====================

*   Nothing, unless the checks have passed their self-test on the domain,
    for the prompts and the models of now (``informal_selftest.passing``):
    a draft that untested checks accepted stays on its prover's branch.
*   No draft that other checks accepted than those of now, in their
    prompts or their models (the ``signature`` of its attempt): the
    self-test speaks for the checks that it tested, and for no others.
*   No draft that may no longer be claimed (``informal_new.cannot_claim``),
    because a solution or an informal result that reached the repository
    since proves as much, or contradicts it.
*   No draft whose challenge is no longer sealed on the content that the
    draft's record names, and none whose reports this machine does not
    hold, or one of whose runs the record of runs cannot take: its record
    is not in ``runs/``, it did not end, or it lacks a field that the gate
    asks of a new entry (``unit_runs.REQUIRED``).

The outcome says which and why. A result that would be in conflict with the
informal result standing on the other side is delivered, and the outcome
and the pull request name the other one: once both are approved, neither
stands, and a person reads both.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import fractions
import json
import os
import pathlib
import shutil

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import budget
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_checks
from loopgt.pipelines import informal_selftest
from loopgt.pipelines import informal_solve
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import ledger
from loopgt.records import review_sources
from loopgt.records import solution_records
from loopgt.records import unit_runs

# The longest subject of a commit that the gate takes.
_SUBJECT = 72
# The round of a result in its record of runs: an informal result is
# delivered once, with its review.
_ROUND = 1
# What the attempts' file adds to an accepted attempt that was written.
_DELIVERED = 'delivered'
# The statuses of a run that a record of runs takes.
_KEPT = (run_record.COMPLETED, run_record.FAILED)


@dataclasses.dataclass(frozen=True)
class AutoInformalOptions:
    """Options of ``auto-solve --informal``.

    Attributes:
        scheduler: The options of the rounds.
        deliver: How far delivery goes, one of ``delivery.LEVELS``.
    """
    scheduler: informal_solve.InformalOptions = informal_solve.InformalOptions()
    deliver: str = delivery.COMMIT


@dataclasses.dataclass(frozen=True)
class InformalDelivered:
    """One informal result that ``auto-solve --informal`` delivered.

    Attributes:
        side: Its direction.
        result: Its id.
        value: Its value, or None for a conjecture.
        branch: The branch that holds it.
        commits: Its two commits, the research and then the review.
        grade: The grade of its review of record.
        conflict: The informal result of the other side that it cannot
            hold together with, or ''.
        problems: What a person should look at in it.
        delivered: What delivery did.
    """
    side: str
    result: str
    value: str | None
    branch: str
    commits: tuple[str, ...]
    grade: str
    conflict: str = ''
    problems: tuple[str, ...] = ()
    delivered: delivery.Delivered = delivery.Delivered()


@dataclasses.dataclass(frozen=True)
class AutoInformalOutcome:
    """What ``auto-solve --informal`` did.

    Attributes:
        challenge: The challenge, ``<domain>@<question>``.
        attempts: How many attempts the provers have made on it.
        refused: Why no round started, or '' (``informal_solve``).
        accepted: The accepted draft of each direction that waited when
            the rounds ended (``informal_solve.InformalOutcome``).
        results: Each informal result delivered.
        not_delivered: Why an accepted draft was not delivered, by its
            result (module docstring, "What is not delivered").
    """
    challenge: str
    attempts: int
    refused: str = ''
    accepted: dict[str, dict] = dataclasses.field(default_factory=dict)
    results: tuple[InformalDelivered, ...] = ()
    not_delivered: dict[str, str] = dataclasses.field(default_factory=dict)


def branch_name(result: str) -> str:
    """Returns the name that the branch of an informal result starts
    from."""
    name = result.removesuffix(informal.SUFFIX)
    return f'{delivery.AGENT_PREFIX}informal-{delivery.slug(name)}'


def _subject(question: str, attempt: Mapping[str, str | None]) -> str:
    """The subject of a result's research commit and the title of its pull
    request, at most ``_SUBJECT`` long."""
    text = (f'Prove {question} informally: {attempt["side"]} '
            f'{attempt["value"] or ""}').rstrip()
    return (text if len(text) <= _SUBJECT else
            f'Prove {question}'[:_SUBJECT - 11] + ' informally')


def _review_subject(result: str) -> str:
    text = f'Record the review of {result}'
    return (text if len(text) <= _SUBJECT else
            'Record the review of the informal result')


def _run_of(attempt: Mapping[str, object], check: str) -> str | None:
    """The last run of a check of an attempt."""
    for found in attempt.get('checks') or ():
        if found.get('check') == check:
            return found.get('run_id')
    return None


def _run_line(root: pathlib.Path, run_id: str | None) -> str:
    """How a summary names a run: its id, its backend and its model, the
    one that the record of runs keeps for it."""
    if not run_id:
        return '-'
    record = pipeline.read_record(root, run_id)
    model = unit_runs.entry(record, None)['model']
    return (f'`{run_id}` (backend `{record.get("backend")}`' +
            (f', model `{model}`' if model else '') + ')')


def summary(root: pathlib.Path, record: Mapping[str, object],
            attempt: Mapping[str, object], unverified: Sequence[str]) -> str:
    """Returns the ``summary.md`` of an informal result (module docstring,
    "Delivery").

    Args:
        root: Repository root, whose ``runs/`` holds the records of the
            runs.
        record: The result's record, with its review.
        attempt: The accepted attempt, with what each check said.
        unverified: The sources that the review could not read.
    """
    lines = [
        f'# Summary: `{record["id"]}`', '', f'{record["claim"]}', '',
        f'No machine read the proof, [{informal.PROOF_NAME}]'
        f'({informal.PROOF_NAME}). Agents checked it, in the order of '
        '`docs/review_modes.md`, "Informal results", and found no error: '
        'that is all that the rows below say.', '',
        f'## {claim_review.RECORD_HEADING}', '',
        'Written by `auto-solve --informal` from the reports of the checks '
        'and the records of their runs. The reasons are in '
        f'[{seal.CLAIM_REVIEW_FILE}]({seal.CLAIM_REVIEW_FILE}).', '',
        f'*   `SIGNIFICANCE: {record["review_significance"]}`, '
        f'`VERDICT: {record["review_verdict"]}`.',
        '*   Informal Prover\'s run: '
        f'{_run_line(root, str(attempt["run_id"]))}.',
        '*   Unverified sources:' + ('' if unverified else ' none.')
    ]
    lines += [f'    *   {source}' for source in unverified]
    lines += [
        '', '| Check | Report | Run | Its closing lines |', '|---|---|---|---|'
    ]
    for found in attempt.get('checks') or ():
        report = informal_checks.by_name(found['check']).report
        words = ', '.join(
            f'`{key}: {word}`' for key, word in found.get('words', {}).items())
        lines.append(f'| `{found["check"]}` | [{report}]({report}) | '
                     f'{_run_line(root, found.get("run_id"))} | {words} |')
    return '\n'.join(lines) + '\n'


def _unrecorded(root: pathlib.Path, run_id: object) -> str:
    """Says why the record of runs of a result cannot take a run, or
    returns ''."""
    if not run_id:
        return ('the attempts\' file does not name its prover\'s run or its '
                'review\'s')
    record = pipeline.read_record(root, str(run_id))
    if not record:
        return (f'the record of the run {run_id} is not in {paths.RUNS_DIR}/ '
                'on this machine')
    if record.get('status') not in _KEPT:
        return f'the run {run_id} has the status "{record.get("status")}"'
    missing = unit_runs.missing(unit_runs.entry(record, None))
    if missing:
        return (f'the run {run_id} was not recorded with ' +
                ', '.join(missing) + ', which the gate asks of a new entry')
    return ''


def _other_checks(root: pathlib.Path, environ: Mapping[str, str],
                  attempt: Mapping[str, object]) -> str:
    """Says in what the checks that accepted a draft differ from those of
    now, the only ones that a self-test of now speaks for, or returns ''."""
    was = attempt.get('signature') or {}
    prompts, models = informal_selftest.signature(root, environ)
    changed = sorted(path for path, digest in prompts.items()
                     if digest != (was.get('prompts') or {}).get(path))
    changed += sorted(
        f'the model of the check `{name}`' for name, model in models.items()
        if model != (was.get('models') or {}).get(name))
    if not changed:
        return ''
    return ('the checks that accepted it are not those of now, and the '
            'self-test speaks only for these: ' + ', '.join(changed) +
            f' changed since. Delete its branch {attempt["branch"]} to have '
            'provers work in its direction again')


def _refusal(root: pathlib.Path, repository: delivery.Repository, unit: str,
             attempt: Mapping[str, object]) -> str:
    """Says why an accepted draft is not delivered now (module docstring,
    "What is not delivered"), or returns ''."""
    domain, _, question = unit.partition('@')
    kept = informal_solve.kept_path(root, unit, int(attempt['number']))
    if not (kept / seal.CLAIM_REVIEW_FILE).is_file():
        return (f'the reports of its checks are not in '
                f'{kept.relative_to(root)} on this machine')
    runs = dict.fromkeys([
        attempt.get('run_id'),
        _run_of(attempt, informal_checks.REVIEW), *(attempt.get('runs') or ())
    ])
    unrecorded = [
        why for why in (_unrecorded(root, run) for run in runs) if why
    ]
    if unrecorded:
        return '; '.join(unrecorded)
    path = (f'{attempt["commit"]}:{paths.RESULTS_DIR}/{attempt["result"]}/'
            f'{ledger.RECORD_NAME}')
    try:
        record = json.loads(repository.git('show', path))
    except (delivery.DeliveryError, ValueError):
        return f'its commit {attempt["commit"]} is not in the repository'
    sealed = (record.get(informal.KEY) or {}).get('sealed')
    if sealed != informal.digests(root, domain, question):
        return (f'the challenge {unit} is no longer sealed on the content '
                'that the draft\'s record names')
    value = attempt.get('value')
    return '; '.join(
        informal_new.cannot_claim(
            root,
            ledger.load_all(root)[0], domain, question, str(attempt['side']),
            None if value is None else fractions.Fraction(str(value))))


def _copy(reports: Mapping[str, pathlib.Path], directory: pathlib.Path,
          review: bool) -> None:
    """Copies into a result's directory the reports of its checks that are
    review files, or those that are not."""
    for name, report in reports.items():
        if claim_review.is_review_file(
                directory.name,
                f'{paths.RESULTS_DIR}/{directory.name}/{name}') == review:
            shutil.copyfile(report, directory / name)


def _record_review(directory: pathlib.Path,
                   run_id: str) -> review_sources.Recorded:
    """Records the review of record in ``result.json`` and its sources, as
    ``claim_review`` does for a claim."""
    path = directory / ledger.RECORD_NAME
    review = directory / seal.CLAIM_REVIEW_FILE
    text = review.read_text(encoding='utf-8')
    record = json.loads(path.read_text(encoding='utf-8'))
    recorded = review_sources.record(
        directory, claim_review.section(text, review_sources.RECORDS_HEADING),
        record.get('unverified_sources', []),
        claim_review.unverified_sources(text))
    record.update(review_verdict=seal.verdict(review),
                  review_significance=ledger.significance(review),
                  review_run=run_id,
                  unverified_sources=recorded.unverified)
    path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + '\n',
                    encoding='utf-8')
    return recorded


@dataclasses.dataclass
class _Delivery:
    """The delivery of the accepted drafts of one challenge."""
    context: pipeline.Context
    repository: delivery.Repository
    unit: str
    level: str

    @property
    def root(self) -> pathlib.Path:
        """Repository root."""
        return self.context.root

    @property
    def question(self) -> str:
        """The question of the challenge."""
        return self.unit.partition('@')[2]

    def _research(self, own: delivery.Repository, folder: str,
                  attempt: Mapping[str, object],
                  reports: Mapping[str, pathlib.Path]) -> str:
        """Writes and commits the research of a result in its work tree."""
        own.git('checkout', str(attempt['commit']), '--', folder)
        directory = own.root / folder
        path = directory / ledger.RECORD_NAME
        record = json.loads(path.read_text(encoding='utf-8'))
        record['research_run'] = attempt['run_id']
        path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + '\n',
                        encoding='utf-8')
        _copy(reports, directory, False)
        with pipeline.agent_delivery(self.context, own) as committer:
            commit = committer.commit(
                f'{_subject(self.question, attempt)}\n\nInformal Prover run '
                f'{attempt["run_id"]} wrote the proof, and the numerical '
                'test of its checks wrote the evidence. No machine read the '
                'proof: agents checked it.', [folder])
        if not commit:
            raise pipeline.PipelineError(
                f'{directory.name}: the research of the draft changes '
                'nothing, so it was not committed')
        return commit

    def _review(self, own: delivery.Repository, folder: str,
                attempt: Mapping[str, object],
                reports: Mapping[str, pathlib.Path]) -> tuple[str, list[str]]:
        """Writes and commits the review of a result in its work tree;
        returns the commit and what could not be recorded."""
        directory = own.root / folder
        _copy(reports, directory, True)
        review_run = str(_run_of(attempt, informal_checks.REVIEW))
        recorded = _record_review(directory, review_run)
        record = json.loads(
            (directory / ledger.RECORD_NAME).read_text(encoding='utf-8'))
        (directory / ledger.SUMMARY_NAME).write_text(summary(
            self.root, record, attempt, recorded.unverified),
                                                     encoding='utf-8')
        runs, left = self._runs(attempt)
        for run_id in runs:
            pipeline.keep_run(self.root, own.root, run_id)
        unit_runs.record_runs(own.root, folder,
                              [(run_id, _ROUND) for run_id in runs])
        with pipeline.agent_delivery(self.context, own) as committer:
            commit = committer.commit(
                f'{_review_subject(directory.name)}\n\nThe review of record, '
                f'run {review_run}, ended with VERDICT: '
                f'{record["review_verdict"]}, graded '
                f'{record["review_significance"]}, after the checks before '
                'it passed.', [folder])
        return commit or '', [*recorded.problems, *left]

    def _runs(self, attempt: Mapping[str,
                                     object]) -> tuple[list[str], list[str]]:
        """The runs that a result's record of runs names: the prover's,
        those of the checks, and those that any of them started, as far
        as the record takes them; and why it takes none of the others."""
        runs = [str(attempt['run_id']), *attempt.get('runs', ())]
        started = {
            run: _unrecorded(self.root, run)
            for run in unit_runs.descendants(self.root, runs)
            if run not in runs
        }
        return runs + [run for run, why in started.items() if not why], [
            f'a run that its runs started is not in its record of runs: {why}'
            for why in started.values()
            if why
        ]

    def write(self, attempt: Mapping[str, object],
              branch: str) -> tuple[list[str], list[str]]:
        """Writes the branch of an accepted draft's result (module
        docstring, "Delivery").

        Returns:
            Its two commits, and what a person should look at. With a
            problem of the ledger, the branch is not to be delivered.
        """
        result = str(attempt['result'])
        folder = f'{paths.RESULTS_DIR}/{result}'
        kept = informal_solve.kept_path(self.root, self.unit,
                                        int(attempt['number']))
        reports = {
            path.name: path
            for path in sorted(kept.iterdir())
            if path.is_file() and path.name != informal.PROOF_NAME
        }
        with seal_solutions.fresh_tree(self.root, self.repository,
                                       str(attempt['base']), branch) as tree:
            own = self.repository.in_tree(tree)
            research = self._research(own, folder, attempt, reports)
            review, problems = self._review(own, folder, attempt, reports)
            written = [
                found for found in ledger.load_all(tree)[0]
                if found.result_id == result
            ]
            refused = (ledger.validate(tree, written[0])
                       if written else ['its record does not read'])
        return [research, review], [
            *(f'the ledger refuses it: {problem}' for problem in refused),
            *problems
        ]

    def _note(self, number: int, branch: str, commits: Sequence[str]) -> None:
        """Names the result's branch and commits in the attempts' file."""
        path = informal_solve.state_path(self.root, self.unit)
        state = json.loads(path.read_text(encoding='utf-8'))
        for attempt in state['attempts']:
            if attempt['number'] == number:
                attempt.update({
                    'branch': branch,
                    _DELIVERED: {
                        'commits': list(commits)
                    }
                })
        path.write_text(json.dumps(state, indent=2) + '\n', encoding='utf-8')

    def _body(self, found: InformalDelivered) -> str:
        """The description of a result's pull request."""
        folder = f'{paths.RESULTS_DIR}/{found.result}'
        record = json.loads(
            self.repository.git(
                'show', f'{found.branch}:{folder}/{ledger.RECORD_NAME}') or
            '{}')
        label = str(record.get('title') or found.result).split(':', 1)[0]
        lines = [
            f'The informal result `{found.result}` of the challenge '
            f'`{self.unit}`: {found.side}' +
            (f' {found.value}' if found.value else '') +
            ', proved in natural language.', '',
            f'No machine read its proof, `{folder}/{informal.PROOF_NAME}`. '
            'Agents checked it in the order of `docs/review_modes.md`, '
            '"Informal results", and the review of record ended with '
            f'`VERDICT: {record.get("review_verdict")}`, graded '
            f'`{found.grade}`. Passing these checks says that agents found '
            'no error, and nothing more.'
        ]
        if found.conflict:
            lines += [
                '', f'It cannot hold together with the informal result '
                f'`{found.conflict}` of the other side: once both are '
                'approved, they are in conflict, neither stands, and a '
                'person reads both.'
            ]
        if found.grade == ledger.KNOWN:
            lines += [
                '', f'The review grades it `{ledger.KNOWN}`: such a result '
                'is by default closed without merging '
                '(`docs/review_modes.md`).'
            ]
        lines += [
            '', f'Question: {label}', '',
            'After its merge, `python -m loopgt seal-solutions` gives it its '
            'row in the index of the results.'
        ]
        return '\n'.join(lines) + '\n'

    def one(self, attempt: Mapping[str, object]) -> InformalDelivered | str:
        """Delivers one accepted draft, or says why not."""
        result = str(attempt['result'])
        domain = self.unit.partition('@')[0]
        value = attempt.get('value')
        delivered = attempt.get(_DELIVERED)
        problems: list[str] = []
        if delivered:
            branch = str(attempt['branch'])
            commits = list(delivered['commits'])
        else:
            refusal = _refusal(self.root, self.repository, self.unit, attempt)
            if refusal:
                return refusal
            branch = self.repository.free_name(branch_name(result))
            try:
                commits, problems = self.write(attempt, branch)
            except BaseException:
                self._drop(branch)
                raise
            refused = [found for found in problems if 'the ledger' in found]
            if refused:
                self._drop(branch)
                return '; '.join(refused)
            self._note(int(attempt['number']), branch, commits)
            self._drop(str(attempt['branch']))
            self.context.log(f'{self.unit}: {result} is on {branch}, in the '
                             f'commits {commits[0][:12]} and {commits[1][:12]}')
        record = json.loads(
            self.repository.git(
                'show', f'{branch}:{paths.RESULTS_DIR}/{result}/'
                f'{ledger.RECORD_NAME}'))
        found = InformalDelivered(
            side=str(attempt['side']),
            result=result,
            value=None if value is None else str(value),
            branch=branch,
            commits=tuple(commits),
            grade=str(record.get('review_significance')),
            conflict=informal_new.conflict(
                self.root,
                ledger.load_all(self.root)[0], domain, self.question,
                str(attempt['side']),
                None if value is None else fractions.Fraction(str(value))) or
            '',
            problems=tuple(problems))
        return dataclasses.replace(found,
                                   delivered=pipeline.publish_agent_work(
                                       self.context, self.repository,
                                       self.level, branch, commits,
                                       _subject(self.question, attempt),
                                       self._body(found)))

    def _drop(self, branch: str) -> None:
        """Deletes a branch, if it is there."""
        if self.repository.git('branch', '--list', branch):
            self.repository.git('branch', '-q', '-D', branch)


def deliver(context: pipeline.Context, repository: delivery.Repository,
            outcome: informal_solve.InformalOutcome,
            level: str) -> tuple[list[InformalDelivered], dict[str, str]]:
    """Delivers the accepted drafts of a challenge that wait (module
    docstring).

    Args:
        context: The pipeline's context.
        repository: The repository.
        outcome: The outcome of the rounds.
        level: How far delivery goes, one of ``delivery.LEVELS``.

    Returns:
        The results delivered, ``lower`` before ``upper``, and why each
        accepted draft that was not delivered was not, by its result.

    Raises:
        PipelineError: If a draft's research changes nothing.
        delivery.DeliveryError: If a git or gh command fails.
    """
    found: list[InformalDelivered] = []
    left: dict[str, str] = {}
    if level == delivery.NONE:
        return found, left
    by_number = {attempt['number']: attempt for attempt in outcome.attempts}
    this = _Delivery(context, repository, outcome.challenge, level)
    for side in sorted(outcome.accepted):
        attempt = by_number[outcome.accepted[side]['number']]
        waits = '' if attempt.get(_DELIVERED) else (
            outcome.selftest or
            _other_checks(context.root, context.environ, attempt))
        if waits:
            left[attempt['result']] = waits
            continue
        one = this.one(attempt)
        if isinstance(one, str):
            left[attempt['result']] = one
        else:
            found.append(one)
    return found, left


def _figures(sides: int, provers: int) -> tuple[int, int, int]:
    """About how many weighted tokens a round takes: its provers; the
    checks that every draft goes through; and all of its checks, if the
    best draft of each direction goes through every one."""
    about = {check.name: check.about for check in informal_checks.CHECKS}
    cheap = (informal_checks.NUMERIC, informal_checks.FIDELITY)
    first = provers * sum(about[name] for name in cheap)
    alone = sum(count for name, count in about.items()
                if name not in (*cheap, informal_checks.ROUND))
    together = about[informal_checks.ROUND] if sides > 1 else 0
    return (provers * informal_selftest.PROVER_ABOUT, first,
            first + sides * alone + together)


def estimate(root: pathlib.Path,
             question: str,
             options: informal_solve.InformalOptions,
             environ: Mapping[str, str] | None = None) -> list[str]:
    """Says what a call would start at most and about how many weighted
    tokens it would use, and starts nothing.

    The figures of the checks are those of ``informal_checks.CHECKS``, and
    that of a prover is assumed (``informal_selftest.PROVER_ABOUT``): no
    such run is on record yet.

    Args:
        root: Repository root.
        question: The question of the challenge.
        options: The options of the rounds.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.

    Returns:
        The lines to print.

    Raises:
        PipelineError: If no register has the question, its challenge does
            not load, or it has none of a direction asked for.
    """
    environ = os.environ if environ is None else environ
    try:
        domain = solution_records.find_domain(root, question)
        challenge = challenges.load(root, domain, question)
    except (solution_records.SolutionRecordsError,
            challenges.ChallengeError) as error:
        raise pipeline.PipelineError(str(error)) from error
    sides = informal_solve.wanted_sides(challenge, options.sides)
    provers = max(options.provers, len(sides))
    proving, first, every = _figures(len(sides), provers)
    lines = [
        f'{challenge.unit}: a round starts {provers} Informal Prover(s), in '
        f'the direction(s) {", ".join(sides)}: about {budget.show(proving)} '
        'weighted tokens, which is assumed, since no such run is on record.',
        f'The checks of a round take between {budget.show(first)}, if the '
        'numerical test or the fidelity check stops every draft, and '
        f'{budget.show(every)}, if the best draft of each direction goes '
        'through every check; more if a draft is stopped late and the next '
        'one of its direction enters.',
        f'At most {options.rounds} round(s) from this commit, those run '
        'before counted, so about '
        f'{budget.show(options.rounds * (proving + every))} at most. The '
        'rounds end with the first that accepts a draft.'
    ]
    refused = informal_new.cap_reached(root,
                                       ledger.load_all(root)[0], domain,
                                       options.cap)
    if refused:
        lines.append(f'No round would start now: {refused}.')
    try:
        untested = informal_selftest.passing(root, domain, environ)
    except pipeline.PipelineError as error:
        untested = str(error)
    if untested:
        lines.append(f'Nothing would be delivered now: {untested}.')
    return lines


def auto_informal(
        root: pathlib.Path,
        question: str,
        options: AutoInformalOptions = AutoInformalOptions(),
        environ: Mapping[str, str] | None = None,
        executor: runner.Executor = runner.run_subprocess,
        git_runner: delivery.Runner = delivery.run_subprocess,
        log: pipeline.Log = pipeline.log_to_stderr) -> AutoInformalOutcome:
    """Runs Informal Provers on a challenge and delivers the drafts that
    its checks accepted.

    Args:
        root: Repository root, a clean work tree on ``main``.
        question: The question of the challenge.
        options: The options of the rounds, and how far delivery goes.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.

    Returns:
        The outcome (module docstring).

    Raises:
        PipelineError: If this runs inside an agent's run, no register has
            the question, HEAD is not on ``main``, or the rounds cannot
            start (``informal_solve.solve``).
        delivery.DeliveryError: If a git or gh command fails.
    """
    environ = os.environ if environ is None else environ
    if environ.get(run_record.RUN_DIR_ENV, '').strip():
        raise pipeline.PipelineError(
            f'{run_record.RUN_DIR_ENV} is set, so this is an agent\'s run: '
            'auto-solve --informal starts agents and records their runs, '
            'which only the operator does, outside every agent run')
    if options.deliver not in delivery.LEVELS:
        raise pipeline.PipelineError(f'unknown delivery "{options.deliver}"')
    try:
        domain = solution_records.find_domain(root, question)
    except solution_records.SolutionRecordsError as error:
        raise pipeline.PipelineError(str(error)) from error
    repository = delivery.Repository(root, git_runner)
    if repository.branch() != delivery.DEFAULT_BRANCH:
        raise pipeline.PipelineError(
            f'start auto-solve --informal on {delivery.DEFAULT_BRANCH}, up to '
            'date with the repository\'s: its results are pull requests '
            'against it')
    outcome = informal_solve.solve(root,
                                   domain,
                                   question,
                                   options.scheduler,
                                   environ=environ,
                                   executor=executor,
                                   git_runner=git_runner,
                                   log=log)
    context = pipeline.make_context(root,
                                    options.scheduler.permission,
                                    options.scheduler.allow_unlocked,
                                    environ=environ,
                                    executor=executor,
                                    log=log,
                                    bot=options.scheduler.bot)
    found, left = deliver(context, repository, outcome, options.deliver)
    return AutoInformalOutcome(challenge=outcome.challenge,
                               attempts=len(outcome.attempts),
                               refused=outcome.refused,
                               accepted=outcome.accepted,
                               results=tuple(found),
                               not_delivered=left)
