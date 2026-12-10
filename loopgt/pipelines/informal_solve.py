"""Informal Provers on a sealed challenge: rounds of drafts and their checks.

``loopgt.pipelines.solve`` runs Solvers, and Lean decides what they did.
This module runs Informal Provers (``agents/roles/informal_prover.md``),
whose proofs no machine reads: each writes a draft of an informal result
(``loopgt.records.informal``), and agents check it
(``informal_round.check``).

Rounds
------

``solve`` starts from HEAD of a clean work tree, the *base*. A round gives
every direction asked for one prover (``sides``; by default every direction
of the challenge), and the places left of ``provers`` to these directions
in turn. Each prover works in a work tree of its own, on a branch
``agent/informal-<question>-<direction>-<stamp>-<n>`` from the base, with a
brief (``brief``) that names

*   the best value of each direction so far, in Lean (the verified
    solutions) and in natural language (the informal results that stand,
    and the drafts that this command accepted);
*   the earlier attempts in its direction: how far each went, the check
    that stopped it and why, and what its prover said it tried;
*   the attempts of Solvers in its direction that this machine holds
    (``solve``, ``runs/solve/<domain>@<question>.json``), as their runs
    reported them: a method that failed in Lean, and where;
*   the ledger of lemmas: the lemmas of earlier drafts, of any direction,
    in which the numerical test, the reading of the draft and the reading
    of each lemma alone found no fault (``passed_lemmas``). A prover may
    take one over with its proof, and the checks read it again there.

The proof of each earlier draft and the reports of its checks are copied
into the prover's work tree, under ``runs/earlier/<n>/``, which git ignores
there.

Drafts
------

What a prover committed is a draft if it is one informal result of its
direction and nothing else: files of ``results/<id>/`` alone, none of them
a review file, a summary or a record of runs, and a result that the
ledger takes (``ledger.validate``): the record and the ``claim.md`` that
the scaffold writes, a ``proof.md`` in the form of a blueprint, and a
``sources.json`` whose records are complete, since the gate asks one of
every new result. It also has to say more than is known
and nothing that Lean has refuted (``informal_new.cannot_claim``, at the
base), and it has to hold together with the accepted draft of the other
direction that waits, if there is one: of two drafts that cannot both
hold, one is wrong, and no check says which.

The drafts of a round then go through their checks together
(``informal_round.check``): the cheap checks for every draft, the readings
and the reviews for the best draft of each direction.

What is kept
------------

Each attempt is recorded in ``runs/solve/<domain>@<question>.informal.json``
with its outcome: ``accepted``, ``stopped`` (a check faulted it), ``not
checked`` (a check did not come about), ``set aside`` (a better draft of
its direction was accepted first) or ``no draft``, with the lemmas of its
draft that are in the ledger, with what each check said last and in which
run, and with what the checks were then, their prompts and their models
(``informal_selftest.signature``): a self-test speaks only for the checks
that it tested. The proof of each draft and the reports of its checks are
kept beside that file, in ``<domain>@<question>.informal/<n>/``, for the
briefs of later rounds and for the delivery of an accepted draft. The
branch of an accepted draft stays; the others are deleted.

An accepted draft *waits* as long as its branch is there and the
repository does not hold its result: from whichever base it was written,
since no build depends on the base, and its record pins the challenge that
it proves. The rounds end when a draft of a direction asked for waits,
after ``rounds`` rounds from this base, or, with a budget, before the
round that follows the one whose runs spent it.

Nothing is delivered here: no pull request, no push, and nothing is
written to the repository's own work tree but ``runs/``. The outcome says
whether the checks have passed their self-test
(``informal_selftest.passing``), without which no draft is to be
delivered, and no round starts while as many informal results of the
domain as the cap allows wait for a reader (``informal_new.cap_reached``).
"""

from collections.abc import Mapping, Sequence
import concurrent.futures
import contextlib
import dataclasses
import fractions
import json
import pathlib
import shutil

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import budget
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_checks
from loopgt.pipelines import informal_round
from loopgt.pipelines import informal_runs
from loopgt.pipelines import informal_selftest
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve as solve_lib
from loopgt.pipelines import solve_briefs
from loopgt.pipelines import solve_checks
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import ledger
from loopgt.records import sources
from loopgt.records import unit_runs

PROVER_ROLE = informal_selftest.PROVER_ROLE
DEFAULT_PROVERS = 2
DEFAULT_ROUNDS = 2
NO_DRAFT = 'no draft'
EARLIER_DIR = 'earlier'
_STATE_SUFFIX = '.informal'
# The files of a result that a prover does not write: the reviews, which
# ``claim_review.is_review_file`` knows, and these.
_NOT_A_PROVERS = ('evidence.md', 'summary.md', 'runs.json')
_LONGEST_REASON = 600
# The checks that read the lemmas of a draft one by one: a lemma that none
# of them faults is in the ledger (module docstring, "Rounds").
_LEDGER_CHECKS = (informal_checks.NUMERIC, informal_checks.DRAFT,
                  informal_checks.LEMMAS)


@dataclasses.dataclass(frozen=True)
class InformalOptions:
    """Options of the rounds.

    Attributes:
        provers: How many Informal Provers run at once, at most.
        rounds: How many rounds to run.
        sides: The directions to work in; empty for every direction of
            the challenge.
        permission: Permission level of every run, or None for the
            environment's.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        bot: The provers act on GitHub as the bot.
        budget: The weighted tokens that the runs of this invocation may
            use (``budget``), or None for no limit. Past it, no further
            round starts.
        cap: The most informal results of the domain that may wait for a
            reader (``informal_new.cap_reached``); None for no limit.
    """
    provers: int = DEFAULT_PROVERS
    rounds: int = DEFAULT_ROUNDS
    sides: tuple[str, ...] = ()
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False
    budget: int | None = None
    cap: int | None = informal_new.DEFAULT_CAP


@dataclasses.dataclass(frozen=True)
class InformalOutcome:
    """What the rounds found on one challenge.

    Attributes:
        challenge: The challenge, ``<domain>@<question>``.
        accepted: The accepted draft of each direction that has one
            waiting (module docstring): its ``side``, ``result``,
            ``value``, ``branch``, ``commit``, ``run_id`` and ``number``.
        attempts: Every attempt, in the order they ran (module docstring).
        refused: Why no round started, or '': the cap.
        selftest: Why nothing of this is to be delivered yet, or '': the
            checks have not passed their self-test for the prompts and
            the models of now.
        run_ids: The runs of this invocation, the provers' and the checks'.
    """
    challenge: str
    accepted: dict[str, dict]
    attempts: tuple[dict, ...]
    refused: str
    selftest: str
    run_ids: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class _Job:
    """One prover's run: its direction, its branch and its task."""
    number: int
    side: str
    branch: str
    task: str


def state_path(root: pathlib.Path, challenge: str) -> pathlib.Path:
    """Returns where the attempts of informal provers on a challenge are
    recorded."""
    return (root / paths.RUNS_DIR / solve_lib.STATE_DIR /
            f'{challenge}{_STATE_SUFFIX}.json')


def kept_path(root: pathlib.Path, challenge: str, number: int) -> pathlib.Path:
    """Returns where the draft of an attempt is kept, with the reports of
    its checks."""
    return (root / paths.RUNS_DIR / solve_lib.STATE_DIR /
            f'{challenge}{_STATE_SUFFIX}' / str(number))


def _load_state(root: pathlib.Path, challenge: str, base: str) -> dict:
    """Reads the attempts on a challenge. From another base, the rounds
    start again, and the earlier attempts stay for the briefs."""
    try:
        found = json.loads(
            state_path(root, challenge).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        found = None
    if not isinstance(found, dict) or not isinstance(found.get('attempts'),
                                                     list):
        found = {'challenge': challenge, 'attempts': []}
    if found.get('base') != base:
        found.update(base=base, rounds=0)
    return found


def _save_state(root: pathlib.Path, state: dict) -> None:
    path = state_path(root, state['challenge'])
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(state, indent=2) + '\n', encoding='utf-8')


def _best(side: str, entries: Sequence[dict]) -> dict | None:
    """The entry with the best value of one side: the highest lower bound,
    the lowest upper bound; for a conjecture, the first."""
    if not entries:
        return None
    if side not in challenges.SIDES:
        return entries[0]
    sign = 1 if side == challenges.LOWER else -1
    return max(entries,
               key=lambda entry: sign * fractions.Fraction(entry['value']))


def known(root: pathlib.Path, domain: str,
          question: str) -> dict[str, dict[str, dict]]:
    """Returns the best of each direction of a challenge in the work tree
    at root: under ``lean`` the verified solution, with its ``claim`` and
    ``value``, and under ``informal`` the informal result that stands, with
    its ``result`` and ``value``. A direction or a kind without one is
    left out."""
    found: dict[str, dict[str, dict]] = {}
    results = ledger.load_all(root)[0]
    checked = {
        result.result_id
        for result in results
        if result.status in informal.CHECKED_STATUSES
    }
    for side, entries in solve_lib.standing(root, domain, question).items():
        best = _best(side,
                     [entry for entry in entries if entry['claim'] in checked])
        if best is not None:
            found.setdefault(side, {})['lean'] = best
    for side, entry in informal_new.standing(root, results, domain,
                                             question).items():
        found.setdefault(side, {})['informal'] = entry
    return found


def passed_lemmas(draft: informal_runs.Draft) -> list[int]:
    """Returns the lemmas of a draft that enter the ledger of its challenge
    (module docstring, "Rounds"): none unless the numerical test, the
    reading of the draft and the reading of each lemma alone all came
    about, and then those that none of the three faults."""
    read: dict[str, informal_checks.Finding] = {}
    for finding in draft.findings:
        if finding.outcome != informal_checks.UNREAD:
            read[finding.check] = finding
    if any(name not in read for name in _LEDGER_CHECKS):
        return []
    faulted = {
        number for name in _LEDGER_CHECKS for number in read[name].lemmas
    }
    return [
        number for number in range(1, draft.lemmas + 1) if number not in faulted
    ]


def said(draft: informal_runs.Draft) -> list[dict]:
    """Returns what each check of a draft said last, in the order they
    ran: its ``check``, its ``outcome``, the ``words`` of its closing lines
    and its ``run_id``, None for a check whose run did not start."""
    last: dict[str, informal_checks.Finding] = {}
    for finding in draft.findings:
        last[finding.check] = finding
    return [{
        'check': name,
        'outcome': finding.outcome,
        'words': dict(finding.words),
        'run_id': draft.run_of.get(name)
    } for name, finding in last.items()]


def _earlier_line(attempt: Mapping[str, object], kept: bool) -> str:
    """The line of an earlier attempt in a prover's brief."""
    parts = [
        f'*   Attempt {attempt["number"]}, run '
        f'`{attempt.get("run_id") or "-"}`: {attempt["outcome"]}' +
        (f' at the check `{attempt["check"]}`' if attempt.get('check') else '')
        + (f', {attempt["value"]}' if attempt.get('value') else '')
    ]
    why = '; '.join([
        str(attempt.get('reason') or ''),
        *[str(problem) for problem in attempt.get('problems') or ()]
    ]).strip('; ')
    if why:
        parts.append(f'Why: {why[:_LONGEST_REASON]}')
    for key, label in (('method', 'Method'), ('obstacle', 'Obstacle')):
        if attempt.get(key):
            parts.append(f'{label}: {attempt[key]}')
    if kept:
        parts.append(
            f'Its proof and the reports of its checks: `{paths.RUNS_DIR}/'
            f'{EARLIER_DIR}/{attempt["number"]}/` in this work tree')
    return '. '.join(parts) + '.'


def _ledger_line(attempt: Mapping[str, object]) -> str:
    """The line of a draft's lemmas in the ledger of a prover's brief."""
    lemmas = ', '.join(f'Lemma {number}' for number in attempt['lemmas'])
    return (f'*   Attempt {attempt["number"]}, `{attempt["side"]}`' +
            (f' {attempt["value"]}' if attempt.get('value') else '') +
            f': {lemmas} of `{paths.RUNS_DIR}/{EARLIER_DIR}/'
            f'{attempt["number"]}/{informal.PROOF_NAME}`.')


def solver_attempts(root: pathlib.Path, challenge: str) -> list[dict]:
    """Returns the attempts of Solvers on a challenge that the scheduler
    of ``solve`` recorded on this machine, oldest first."""
    try:
        found = json.loads(
            solve_lib.state_path(root, challenge).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return []
    attempts = found.get('attempts') if isinstance(found, dict) else None
    return [
        attempt for attempt in attempts or ()
        if isinstance(attempt, dict) and attempt.get('outcome')
    ] if isinstance(attempts, list) else []


def brief(challenge: challenges.Challenge,
          side: str,
          best: Mapping[str, Mapping[str, dict]],
          attempts: Sequence[dict],
          kept: Sequence[int],
          solvers: Sequence[dict] = ()) -> str:
    """Returns an Informal Prover's task (module docstring, "Rounds").

    Args:
        challenge: The challenge.
        side: The direction to work in.
        best: The best of each direction (``known``), and under ``draft``
            the draft that this command accepted, with its ``result``,
            ``value`` and ``branch``.
        attempts: The attempts on the challenge so far, of any direction.
        kept: The numbers of those whose proof and reports the prover's
            work tree holds.
        solvers: The attempts of Solvers in this direction
            (``solver_attempts``).
    """
    lines = [
        f'Prove in natural language, as an informal result, the direction '
        f'`{side}` of the challenge `{challenge.unit}`, as '
        f'`{runner.ROLES_DIR}/{PROVER_ROLE}.md` and '
        f'`{informal_checks.PROOF_PROMPT}` say, in this work tree.', ''
    ]
    for direction in solve_lib.directions(challenge):
        found = best.get(direction, {})
        if 'lean' in found:
            lines.append(
                f'*   The best `{direction}` in Lean: '
                f'{found["lean"].get("value") or "proved"}, by the verified '
                f'solution `{found["lean"]["claim"]}`.')
        for kind, where in (('informal', ''), ('draft', ' on the branch `{}`')):
            if kind in found:
                lines.append(f'*   The best `{direction}` in natural language: '
                             f'{found[kind].get("value") or "proved"}, by '
                             f'`{found[kind]["result"]}`' +
                             where.format(found[kind].get('branch')) +
                             ', which agents checked and Lean did not.')
        if not found:
            lines.append(f'*   Nothing is proved of `{direction}` yet, in '
                         'Lean or in natural language, beyond the baseline '
                         'of the challenge.')
    earlier = [attempt for attempt in attempts if attempt['side'] == side]
    if earlier:
        lines += ['', 'Earlier attempts in this direction:', '']
        lines += [
            _earlier_line(attempt, attempt['number'] in kept)
            for attempt in earlier
        ]
    if solvers:
        lines += [
            '', 'Attempts of Solvers in this direction, who prove in Lean '
            f'(`{runner.ROLES_DIR}/solver.md`), as their runs reported '
            'them. What stopped a formal proof need not stop yours:', ''
        ]
        lines += [solve_briefs.earlier_line(attempt) for attempt in solvers]
    ledger_ = [
        attempt for attempt in attempts
        if attempt.get('lemmas') and attempt['number'] in kept
    ]
    if ledger_:
        lines += [
            '', 'Lemmas of earlier drafts in which the numerical test and '
            'two readings found no fault. You may take one over as a lemma '
            'of yours, with its proof: the checks read it again there.', ''
        ]
        lines += [_ledger_line(attempt) for attempt in ledger_]
    lines += [
        '', 'In this run: one informal result, in this direction, strictly '
        'better than the best of this direction named at the top of this '
        'task, in Lean and in natural language; the values of the attempts '
        'set no bar. Commit its directory '
        'on the branch you are on; do not push and open no pull request: '
        'the scheduler that started you has the draft checked. End with '
        f'the four lines of `{informal_checks.PROOF_PROMPT}`, step 6.'
    ]
    return '\n'.join(lines) + '\n'


@dataclasses.dataclass
class _Scheduler:
    """One invocation of ``solve``."""
    root: pathlib.Path
    challenge: challenges.Challenge
    sides: tuple[str, ...]
    base: str
    options: InformalOptions
    context: pipeline.Context
    repository: delivery.Repository
    git_runner: delivery.Runner
    state: dict
    run_ids: list[str] = dataclasses.field(default_factory=list)

    def _exists(self, branch: str) -> bool:
        return bool(
            self.repository.git('branch', '--list', '--format=%(refname:short)',
                                branch))

    def accepted(self) -> dict[str, dict]:
        """The best accepted draft of each direction that waits (module
        docstring, "What is kept")."""
        found: dict[str, list[dict]] = {}
        for attempt in self.state['attempts']:
            if (attempt['outcome'] == informal_round.ACCEPTED and
                    self._exists(attempt['branch']) and
                    not (self.root / paths.RESULTS_DIR /
                         attempt['result']).exists()):
                found.setdefault(attempt['side'], []).append(attempt)
        return {
            side: _best(side, entries) or {} for side, entries in found.items()
        }

    def done(self) -> bool:
        """Whether an accepted draft of a direction asked for waits."""
        return any(side in self.sides for side in self.accepted())

    def best(self) -> dict[str, dict[str, dict]]:
        """What a brief names: the best of each direction at the base
        (``known``) and the accepted draft of this command."""
        found = known(self.root, self.challenge.domain, self.challenge.question)
        for side, attempt in self.accepted().items():
            found.setdefault(side, {})['draft'] = attempt
        return found

    def spent(self) -> bool:
        """Whether the runs of this invocation, with the runs they started,
        have spent its budget; logs how much they used."""
        limit = self.options.budget
        if limit is None:
            return False
        used = budget.spent(
            self.root,
            [*self.run_ids, *unit_runs.descendants(self.root, self.run_ids)])
        unit = self.challenge.unit
        if used < limit:
            self.context.log(f'{unit}: {budget.show(used)} of a budget of '
                             f'{budget.show(limit)} tokens spent')
            return False
        self.context.log(
            f'{unit}: the budget of {budget.show(limit)} tokens is spent: '
            f'the runs of this command used {budget.show(used)}, weighted, '
            'so no further round starts. Run it again to go on, with a '
            'budget for the next rounds')
        return True

    def kept(self) -> list[int]:
        """The attempts whose draft is kept (``kept_path``)."""
        return [
            attempt['number']
            for attempt in self.state['attempts']
            if kept_path(self.root, self.challenge.unit,
                         attempt['number']).is_dir()
        ]

    def jobs(self) -> list[_Job]:
        """The runs of the next round (module docstring, "Rounds")."""
        best = self.best()
        kept = self.kept()
        solvers = solver_attempts(self.root, self.challenge.unit)
        found = []
        number = len(self.state['attempts'])
        for index in range(max(self.options.provers, len(self.sides))):
            side = self.sides[index % len(self.sides)]
            number += 1
            branch = self.repository.free_name(
                f'{delivery.AGENT_PREFIX}informal-'
                f'{delivery.slug(self.challenge.question)}-{side}-'
                f'{delivery.stamp()}-{number}')
            found.append(
                _Job(
                    number, side, branch,
                    brief(self.challenge, side, best, self.state['attempts'],
                          kept, [
                              attempt for attempt in solvers
                              if attempt.get('side') == side
                          ])))
        return found

    def _run_one(self, job: _Job,
                 tree: pathlib.Path) -> run_record.RunRecord | Exception:
        """Runs one prover in its work tree, which first gets the earlier
        drafts; a failure to start is its own, not the round's."""
        try:
            for number in self.kept():
                shutil.copytree(
                    kept_path(self.root, self.challenge.unit, number),
                    tree / paths.RUNS_DIR / EARLIER_DIR / str(number))
            return pipeline.run_role(
                dataclasses.replace(self.context, root=tree), PROVER_ROLE,
                job.task)
        except Exception as error:  # pylint: disable=broad-exception-caught
            return error

    def _attempt(self, job: _Job, record: run_record.RunRecord | Exception,
                 outcome: str, **fields) -> dict:
        """The entry of an attempt."""
        run_id = None if isinstance(record, Exception) else record.run_id
        lines = solve_lib.closing_lines(informal_runs.output(
            self.root, run_id)) if run_id else {}
        return {
            'number': job.number,
            'round': self.state['rounds'] + 1,
            'base': self.base,
            'side': job.side,
            'branch': job.branch,
            'run_id': run_id,
            'outcome': outcome,
            'result': None,
            'value': None,
            'commit': None,
            'check': '',
            'reason': '',
            'problems': [],
            'lemmas': [],
            'checks': [],
            'runs': [],
            'signature': {},
            'method': lines.get('METHOD', ''),
            'obstacle': lines.get('OBSTACLE', ''),
            'said': lines.get('ATTEMPT', ''),
            'searched': lines.get('SEARCHED', ''),
            **fields,
        }

    def draft(self, job: _Job,
              record: run_record.RunRecord) -> informal_runs.Draft | list[str]:
        """Reads what a prover committed as a draft (module docstring,
        "Drafts"), or says why it is none."""
        if not record.ok:
            return [f'the run ended with status "{record.status}"']
        head = self.repository.git('rev-parse', job.branch)
        if head == self.base:
            return ['it commits nothing']
        changed = self.repository.git('diff', '--name-only', '--no-renames',
                                      self.base, head).splitlines()
        results = sorted({
            path.split('/')[1]
            for path in changed
            if path.startswith(f'{paths.RESULTS_DIR}/') and path.count('/') > 1
        })
        if len(results) != 1 or not results[0].endswith(informal.SUFFIX):
            return [
                'it does not commit one informal result: it changes ' +
                (', '.join(results) or 'none')
            ]
        place = f'{paths.RESULTS_DIR}/{results[0]}/'
        other = [
            path for path in changed
            if not path.startswith(place) or claim_review.is_review_file(
                results[0], path) or path[len(place):] in _NOT_A_PROVERS or
            path[len(place):].startswith(f'{paths.RUNS_DIR}/')
        ]
        if other:
            return [
                'it changes files that are not a prover\'s: ' + ', '.join(other)
            ]
        try:
            draft = informal_runs.load(self.repository, head, results[0])
        except pipeline.PipelineError as error:
            return [str(error)]
        unit = self.challenge
        if (draft.domain, draft.question,
                draft.side) != (unit.domain, unit.question, job.side):
            return [
                f'its result is not of the direction `{job.side}` of '
                f'{unit.unit}'
            ]
        return self._refusals(draft) or draft

    def _refusals(self, draft: informal_runs.Draft) -> list[str]:
        """Why a draft of this challenge may not go to the checks: the
        ledger's rules for its files, and what it may claim."""
        with seal_solutions.fresh_tree(self.root, self.repository,
                                       draft.commit) as tree:
            record = [
                result for result in ledger.load_all(tree)[0]
                if result.result_id == draft.result
            ]
            problems = ledger.validate(
                tree, record[0]) if record else ['its record does not read']
            if not (tree / sources.result_path(draft.result)).is_file():
                problems.append(
                    f'it has no {sources.FILE_NAME}: a new result lists '
                    'what it cites (docs/source_records.md)')
        if problems:
            return problems
        problems = list(
            informal_new.cannot_claim(self.root,
                                      ledger.load_all(self.root)[0],
                                      draft.domain, draft.question, draft.side,
                                      draft.value))
        value = None if draft.value is None else str(draft.value)
        for side, other in self.accepted().items():
            if side != draft.side and solve_lib.crossing(
                    self.challenge, {
                        side: other,
                        draft.side: {
                            'value': value
                        }
                    }):
                problems.append(
                    f'it cannot hold together with the draft '
                    f'`{other["result"]}` of the direction `{side}`, which '
                    f'was accepted before it on the branch '
                    f'`{other["branch"]}`: one of the two is wrong, and no '
                    'check says which')
        return problems

    def _keep(self, number: int, draft: informal_runs.Draft) -> None:
        """Keeps the proof of a draft and the reports of its checks."""
        target = kept_path(self.root, self.challenge.unit, number)
        target.mkdir(parents=True, exist_ok=True)
        proof = self.repository.git(
            'show', f'{draft.commit}:{paths.RESULTS_DIR}/{draft.result}/'
            f'{informal.PROOF_NAME}')
        (target / informal.PROOF_NAME).write_text(proof + '\n',
                                                  encoding='utf-8')
        for name, text in draft.reports.items():
            (target / name).parent.mkdir(parents=True, exist_ok=True)
            (target / name).write_text(text, encoding='utf-8')

    def _prove(self,
               jobs: Sequence[_Job]) -> list[run_record.RunRecord | Exception]:
        """Runs the provers of a round, each in a work tree on its branch,
        and keeps the files of their runs."""
        with contextlib.ExitStack() as stack:
            trees = [
                stack.enter_context(
                    seal_solutions.fresh_tree(self.root, self.repository,
                                              self.base, job.branch))
                for job in jobs
            ]
            with concurrent.futures.ThreadPoolExecutor(
                    max_workers=self.options.provers) as pool:
                records = list(pool.map(self._run_one, jobs, trees))
            for tree, record in zip(trees, records):
                if isinstance(record, run_record.RunRecord):
                    found = [
                        record.run_id,
                        *unit_runs.descendants(tree, [record.run_id])
                    ]
                    for run_id in found:
                        pipeline.keep_run(tree, self.root, run_id)
                    self.run_ids.append(record.run_id)
        return records

    def _drop(self, jobs: Sequence[_Job]) -> None:
        """Deletes the branches of jobs."""
        for job in jobs:
            if self._exists(job.branch):
                self.repository.git('branch', '-q', '-D', job.branch)

    def round(self) -> None:
        """Runs one round and records its attempts."""
        jobs = self.jobs()
        self.context.log(
            f'{self.challenge.unit}: round {self.state["rounds"] + 1}, '
            f'{len(jobs)} Informal Prover(s): ' +
            ', '.join(job.side for job in jobs))
        try:
            records = self._prove(jobs)
        except BaseException:
            self._drop(jobs)
            raise
        errors = [record for record in records if isinstance(record, Exception)]
        if len(errors) == len(records):
            # Nothing started: a problem of the set-up, not of a prover.
            self._drop(jobs)
            raise errors[0]
        tampered = solve_checks.packages_problems(self.root, self.git_runner)
        attempts: list[dict] = []
        drafts: list[informal_runs.Draft] = []
        for job, record in zip(jobs, records):
            if isinstance(record, Exception):
                found: informal_runs.Draft | list[str] = [
                    f'the Informal Prover did not start: {record}'
                ]
            else:
                found = list(tampered) or self.draft(job, record)
            if isinstance(found, list):
                attempts.append(
                    self._attempt(job, record, NO_DRAFT, problems=found))
            else:
                attempts.append(
                    self._attempt(job,
                                  record,
                                  '',
                                  result=found.result,
                                  value=(None if found.value is None else str(
                                      found.value)),
                                  commit=found.commit))
                drafts.append(found)
        self._record(jobs, attempts, drafts)
        if tampered:
            raise pipeline.PipelineError(
                'the Lean packages that the work trees share changed during a '
                'round of Informal Provers, so none of its drafts counts: ' +
                '; '.join(tampered) + '. Restore them (lake) before going on')

    def _record(self, jobs: Sequence[_Job], attempts: Sequence[dict],
                drafts: Sequence[informal_runs.Draft]) -> None:
        """Has the drafts of a round checked, and records its attempts. If
        the checks do not end, the drafts are recorded as not checked, and
        the error is raised after that."""
        unit = self.challenge.unit
        error = None
        try:
            verdicts = informal_round.check(self.context, self.repository,
                                            self.base, drafts)
        except pipeline.PipelineError as raised:
            error = raised
            verdicts = [
                informal_round.Verdict(
                    draft,
                    informal_round.NOT_CHECKED,
                    reason=f'the checks of the round did not end: {raised}')
                for draft in drafts
            ]
        by_commit = {verdict.draft.commit: verdict for verdict in verdicts}
        signature = dict(
            zip(('prompts', 'models'),
                informal_selftest.signature(self.root, self.context.environ)))
        for job, attempt in zip(jobs, attempts):
            verdict = by_commit.get(attempt['commit'])
            if verdict is not None:
                attempt.update(outcome=verdict.outcome,
                               check=verdict.check,
                               reason=verdict.reason,
                               lemmas=passed_lemmas(verdict.draft),
                               checks=said(verdict.draft),
                               runs=list(verdict.draft.runs),
                               signature=signature)
                self._keep(job.number, verdict.draft)
                self.run_ids += [
                    run for run in verdict.draft.runs if run not in self.run_ids
                ]
            self.state['attempts'].append(attempt)
            self.context.log(
                f'{unit}: {job.side}: run {attempt["run_id"] or "-"}: '
                f'{attempt["outcome"]}' +
                (f', {attempt["value"]}' if attempt['value'] else '') +
                (f' at the check "{attempt["check"]}"' if attempt['check'] else
                 '') + (f' ({"; ".join(attempt["problems"])})'
                        if attempt['problems'] else ''))
            if attempt['outcome'] != informal_round.ACCEPTED:
                self._drop([job])
        self.state['rounds'] += 1
        _save_state(self.root, self.state)
        if error is not None:
            raise error

    def outcome(self, refused: str) -> InformalOutcome:
        """The outcome of the rounds run."""
        keys = ('side', 'result', 'value', 'branch', 'commit', 'run_id',
                'number')
        selftest = informal_selftest.passing(self.root, self.challenge.domain,
                                             self.context.environ)
        return InformalOutcome(challenge=self.challenge.unit,
                               accepted={
                                   side: {
                                       key: entry[key] for key in keys
                                   } for side, entry in self.accepted().items()
                               },
                               attempts=tuple(self.state['attempts']),
                               refused=refused,
                               selftest=selftest or '',
                               run_ids=tuple(self.run_ids))


def wanted_sides(challenge: challenges.Challenge,
                 wanted: Sequence[str]) -> tuple[str, ...]:
    """Returns the directions to work in: those asked for, in the
    challenge's order, or all of its directions.

    Raises:
        PipelineError: If the challenge has none of a direction asked for.
    """
    every = solve_lib.directions(challenge)
    unknown = [side for side in wanted if side not in every]
    if unknown:
        raise pipeline.PipelineError(f'{challenge.unit} has no direction ' +
                                     ', '.join(
                                         f'"{side}"' for side in unknown) +
                                     ': its directions are ' + ', '.join(every))
    return tuple(side for side in every if side in wanted) or every


def _challenge(root: pathlib.Path, domain: str, question: str,
               options: InformalOptions) -> challenges.Challenge:
    """Reads the challenge of the rounds, and refuses options that do not
    fit and a challenge that Informal Provers do not start on."""
    if options.provers < 1 or options.rounds < 0:
        raise pipeline.PipelineError(
            'provers is a number from 1, and rounds a number from 0')
    if options.budget is not None and options.budget <= 0:
        raise pipeline.PipelineError('a budget is above 0')
    try:
        challenge = challenges.load(root, domain, question)
    except challenges.ChallengeError as error:
        raise pipeline.PipelineError(str(error)) from error
    wanted_sides(challenge, options.sides)
    if seal.uncalibrated(root, challenge.unit) is not None:
        raise pipeline.PipelineError(
            f'{challenge.unit}: Informal Provers start only on a sealed or '
            'frozen, calibrated challenge: '
            f'{seal.uncalibrated(root, challenge.unit)}')
    return challenge


def solve(root: pathlib.Path,
          domain: str,
          question: str,
          options: InformalOptions = InformalOptions(),
          environ: Mapping[str, str] | None = None,
          executor: runner.Executor = runner.run_subprocess,
          git_runner: delivery.Runner = delivery.run_subprocess,
          log: pipeline.Log = pipeline.log_to_stderr) -> InformalOutcome:
    """Runs Informal Provers on a sealed challenge, from HEAD, and has their
    drafts checked (module docstring).

    Args:
        root: Repository root, a clean work tree whose HEAD is the base.
        domain: The domain.
        question: The question of the challenge.
        options: How many provers, how many rounds, in which directions,
            and their run flags.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        The outcome. Nothing is delivered.

    Raises:
        PipelineError: If the challenge cannot be read, is not calibrated
            or has no such direction, the options do not fit, a run of
            another pipeline in this work tree has not ended, no second
            model is set for the second reading, no prover of a round
            starts, the shared Lean packages changed during a round, or a
            run of a check was voided. The attempts recorded before stay.
        delivery.DeliveryError: If the work tree has changes, or a git
            command fails.
        backends.BackendError: If no backend can be chosen for a role.
        run_record.RunRefusedError: If a role would run at a permission
            level that a headless run cannot work at.
    """
    challenge = _challenge(root, domain, question, options)
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them first')
    try:
        context = pipeline.make_context(
            root,
            options.permission,
            options.allow_unlocked,
            environ=environ,
            executor=executor,
            log=log,
            bot=options.bot,
            roles=sorted({check.role for check in informal_checks.CHECKS} |
                         {PROVER_ROLE}))
    except backends.BackendError as error:
        raise pipeline.PipelineError(str(error)) from error
    informal_runs.second_environ(context.environ)
    base = repository.git('rev-parse', 'HEAD')
    scheduler = _Scheduler(root, challenge,
                           wanted_sides(challenge, options.sides), base,
                           options, context, repository, git_runner,
                           _load_state(root, challenge.unit, base))
    refused = informal_new.cap_reached(root,
                                       ledger.load_all(root)[0], domain,
                                       options.cap) or ''
    while (not refused and scheduler.state['rounds'] < options.rounds and
           not scheduler.done() and not scheduler.spent()):
        scheduler.round()
    return scheduler.outcome(refused)
