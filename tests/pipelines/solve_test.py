"""Tests for loopgt.pipelines.solve: the scheduler of ``--auto-solve``.

The Solvers are scripted and Lean is a stand-in; git, the work trees, the
runs and the checks are real.
"""

import json
import os
import pathlib
import re
import shutil
import tempfile
import threading
import unittest

from loopgt.core import solutions
from loopgt.launcher import run_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve
from loopgt.pipelines import solve_advice
from loopgt.pipelines import solve_checks
from loopgt.pipelines import solve_planning
from loopgt.records import scaffold
from tests import fake_lean
from tests import fake_repo
from tests.records import unit_runs_test

QUESTION = 'worst_ratio'
_DIRECTION = re.compile(r'in the direction `(\w+)`')


def _quiet(_):
    pass


class ProvedTheorems:
    """The stand-in for Lean: it proves the theorems that a Solver says it
    proved, in any work tree."""

    def __init__(self):
        self.proved = set()
        self.lock = threading.Lock()

    def add(self, theorem: str) -> None:
        """Proves a theorem from now on."""
        with self.lock:
            self.proved.add(theorem)

    def __call__(self, command, cwd):
        return fake_lean.one_by_one(self._answer)(command, cwd)

    def _answer(self, command, cwd):
        del cwd  # Unused.
        if list(command[:2]) == ['lake', 'build']:
            return 0, ''
        if (fake_repo.checked_theorem(command) in self.proved or
                fake_repo.proves_calibration(command)):
            return 0, fake_repo.checked_output(command=command)
        return 0, fake_repo.checked_output('sorryAx',
                                           module='Init.Prelude',
                                           command=command)


class ScriptedSolver:
    """Plays the Solver: in each direction it takes the next of its plans.

    A plan is a dict: ``value`` (for a bound), ``proves`` (whether Lean then
    proves it), ``extra`` (another file it also changes), ``code`` (the exit
    code of the run), ``commit`` (whether it commits), ``searched`` (what it
    says it searched without success), ``helper`` (it starts a run of its
    own). It ends with the four closing lines.

    Attributes:
        tasks: The task of each run, by direction.
    """

    def __init__(self, lean: ProvedTheorems, plans: dict[str, list[dict]]):
        self.lean = lean
        self.plans = {side: list(found) for side, found in plans.items()}
        self.tasks: dict[str, list[str]] = {}
        self.lock = threading.Lock()

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        task = (cwd / env[run_record.RUN_DIR_ENV] / 'prompt.md').read_text()
        side = _DIRECTION.search(task).group(1)
        with self.lock:
            self.tasks.setdefault(side, []).append(task)
            plan = self.plans[side].pop(0)
        if plan.get('raises'):
            raise OSError('the agent is not installed')
        value = plan.get('value')
        scaffold.new_solution(cwd, QUESTION, side, value, 'scripted 1.0',
                              'scripted-model')
        claim = solutions.claim_name(
            QUESTION, side,
            None if value is None else solutions.parse_value(value))
        if plan.get('proves', True):
            self.lean.add(f'{solutions.namespace("toy", claim)}.'
                          f'{solutions.THEOREM}')
        if plan.get('extra'):
            (cwd / plan['extra']).write_text('changed\n')
        if plan.get('move'):
            fake_repo.git(cwd, 'mv', plan['move'],
                          f'results/{claim}/{pathlib.Path(plan["move"]).name}')
        if plan.get('link'):
            (cwd / 'results' / claim / 'link').symlink_to('/etc/hosts')
        if plan.get('helper'):
            write_helper(cwd, env[run_record.RUN_DIR_ENV])
        if plan.get('package'):
            (cwd / '.lake' / 'packages' / 'pkg' /
             'Pkg.lean').write_text('theorem forged : True := trivial\n')
        if plan.get('commit', True):
            fake_repo.git(cwd, 'add', '-A')
            fake_repo.git(cwd, 'commit', '-q', '-m',
                          f'Solve {QUESTION} in the direction {side}')
        said = 'proved' if plan.get('proves', True) else 'failed'
        (cwd / env[run_record.RUN_DIR_ENV] / run_record.OUTPUT_NAME).write_text(
            f'Done.\nATTEMPT: {said} {value or ""}\n'
            f'METHOD: {plan.get("method", "by hand")}\n'
            f'OBSTACLE: {plan.get("obstacle", "none")}\n'
            f'SEARCHED: {plan.get("searched", "none")}\n')
        return plan.get('code', 0)


HELPER = '20261205T120000Z-explorer-claude-code-5e6f'


def write_helper(tree: pathlib.Path, run_dir: str) -> None:
    """Writes the record of a run that a Solver's run started, in its work
    tree, as the launcher would."""
    parent = json.loads((tree / run_dir / 'run.json').read_text())['run_id']
    folder = tree / 'runs' / HELPER
    folder.mkdir(parents=True)
    (folder / 'run.json').write_text(
        json.dumps(
            unit_runs_test.run_record(HELPER,
                                      parent_run=parent,
                                      status='completed')))
    (folder / 'prompt.md').write_text('Explore.\n')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class ScriptedPlanner:
    """Plays the planner of a round: it writes the next of its plans to its
    run directory. A plan is what ``plan.json`` holds, a text to write as it
    is, or None for a run that fails.

    Attributes:
        tasks: The task of each run.
    """

    # The file that the run writes.
    name = solve_planning.NAME

    def __init__(self, plans):
        self.plans = list(plans)
        self.tasks: list[str] = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        folder = cwd / env[run_record.RUN_DIR_ENV]
        self.tasks.append((folder / 'prompt.md').read_text())
        plan = self.plans.pop(0)
        if plan is None:
            return 1
        (folder / self.name
        ).write_text(plan if isinstance(plan, str) else json.dumps(plan))
        return 0


class ScriptedAdvisor(ScriptedPlanner):
    """Plays the Advisor of a round, as ``ScriptedPlanner`` plays its
    planner: it writes the next of its advices to its run directory."""
    name = solve_advice.NAME


def agents(solver, planner, advisor=None):
    """Returns an executor that plays the Solvers, the planner and the
    Advisor. The last two are Researchers: their tasks tell them apart."""

    def executor(argv, cwd, env, stdin):
        if env['LOOPGT_ROLE'] != solve_planning.PLANNER_ROLE:
            return solver(argv, cwd, env, stdin)
        task = (cwd / env[run_record.RUN_DIR_ENV] / 'prompt.md').read_text()
        agent = advisor if 'This run advises:' in task else planner
        return agent(argv, cwd, env, stdin)

    return executor


def route(side: str, family: str, text: str = 'Start with it.', **more) -> dict:
    """Returns one route of a plan, as ``plan.json`` holds it."""
    return {'direction': side, 'family': family, 'route': text, **more}


class SolveTest(fake_repo.TestCase):
    """The scheduler on the toy challenge, a bound with two sides."""

    kind = 'bound'

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.write_solvable(self.root, kind=self.kind)
        fake_repo.init_git(self.root)
        self.lean = ProvedTheorems()
        self.solver = None

    def solve(self, plans, log=_quiet, **options) -> solve.SolveOutcome:
        """Runs the scheduler with a scripted Solver that follows plans."""
        self.solver = ScriptedSolver(self.lean, plans)
        options.setdefault('rounds', 1)
        # The planned rounds have their tests (``solve_planning_test``).
        options.setdefault('planning', False)
        return solve.solve(self.root,
                           'toy',
                           QUESTION,
                           solve.SolveOptions(**options),
                           environ=fake_repo.ENVIRON,
                           executor=fake_repo.reporting(self.solver),
                           runner_factory=lambda env: self.lean,
                           git_runner=fake_repo.git_runner,
                           log=log)

    def branches(self) -> list[str]:
        """The Solvers' branches that are left."""
        return fake_repo.git(self.root, 'branch', '--format=%(refname:short)',
                             '--list', 'agent/*').split()

    def test_each_direction_gets_a_solver_and_the_best_is_kept(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'method': 'a cycle of three players'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertEqual(outcome.crossing, '')
        self.assertEqual(sorted(outcome.best), ['lower', 'upper'])
        self.assertEqual(outcome.best['lower']['value'], '17/12')
        self.assertEqual(outcome.best['upper']['value'], '2')
        self.assertEqual(
            sorted(self.branches()),
            sorted(entry['branch'] for entry in outcome.best.values()))
        # Every run's files are in the root's runs/, and every tree is gone.
        for run_id in outcome.run_ids:
            self.assertTrue(
                (self.root / 'runs' / run_id / 'run.json').is_file())
        self.assertEqual(
            fake_repo.git(self.root, 'worktree', 'list').count('\n'), 0)
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        lower = [a for a in outcome.attempts if a['side'] == 'lower'][0]
        self.assertEqual(lower['method'], 'a cycle of three players')
        state = json.loads(
            solve.state_path(self.root, f'toy@{QUESTION}').read_text())
        self.assertEqual(state['rounds'], 1)

    def test_an_unproved_attempt_does_not_count(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'proves': False,
                'obstacle': 'the induction step'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertEqual(sorted(outcome.best), ['upper'])
        lower = [a for a in outcome.attempts if a['side'] == 'lower'][0]
        self.assertEqual(lower['outcome'], solve.NOT_VERIFIED)
        self.assertIn('does not prove', ' '.join(lower['problems']))
        self.assertEqual(lower['obstacle'], 'the induction step')
        self.assertNotIn(lower['branch'], self.branches())

    def test_an_attempt_that_changes_another_file_does_not_count(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'extra': 'README.md'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        lower = [a for a in outcome.attempts if a['side'] == 'lower'][0]
        self.assertEqual(lower['outcome'], solve.NOT_VERIFIED)
        self.assertIn('README.md', ' '.join(lower['problems']))
        self.assertNotIn('lower', outcome.best)

    def test_a_run_that_fails_or_commits_nothing_does_not_count(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'code': 1
            }],
            'upper': [{
                'value': '2',
                'commit': False
            }]
        })
        self.assertEqual(outcome.best, {})
        problems = {a['side']: a['problems'] for a in outcome.attempts}
        self.assertIn('the run is failed', problems['lower'])
        self.assertIn('it commits nothing', problems['upper'])

    def test_what_was_searched_is_kept_and_told(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12',
                    'proves': False,
                    'searched': 'n <= 6; exhaustive; nothing above 17/12',
                    'helper': True
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            },
            rounds=2)
        lower = [a for a in outcome.attempts if a['side'] == 'lower']
        self.assertEqual(lower[0]['searched'],
                         'n <= 6; exhaustive; nothing above 17/12')
        self.assertEqual(lower[1]['searched'], 'none')
        self.assertIn(
            'Searched without success: n <= 6; exhaustive; nothing above '
            '17/12.', self.solver.tasks['lower'][1])
        self.assertNotIn('Searched without success',
                         self.solver.tasks['upper'][1])
        # The run that the Solver started is kept with its own.
        self.assertTrue((self.root / 'runs' / HELPER / 'run.json').is_file())

    def test_the_next_round_is_told_and_must_beat_the_best(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12',
                    'method': 'three players',
                    'obstacle': 'four players'
                }, {
                    'value': '3/2'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            },
            rounds=3,
            solvers=2)
        self.assertEqual(outcome.best['lower']['value'], '3/2')
        self.assertEqual(outcome.best['upper']['value'], '9/5')
        second = self.solver.tasks['lower'][1]
        self.assertIn('Method: three players', second)
        self.assertIn('Obstacle: four players', second)
        self.assertIn('The best `lower` so far: 17/12', second)
        self.assertIn('git show agent/solve-', second)
        upper = [a for a in outcome.attempts if a['side'] == 'upper']
        self.assertIn('it does not beat the best upper, 2',
                      upper[1]['problems'])
        # Only the best of each direction keeps its branch.
        self.assertEqual(len(self.branches()), 2)

    def test_more_solvers_than_directions_share_the_directions(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }]
            },
            solvers=3)
        self.assertEqual([a['side'] for a in outcome.attempts],
                         ['lower', 'upper', 'lower'])
        self.assertEqual(outcome.best['lower']['value'], '3/2')

    def test_sides_that_cross_are_not_kept(self):
        outcome = self.solve({
            'lower': [{
                'value': '3'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertEqual(outcome.best, {})
        self.assertIn('cannot both hold', outcome.crossing)

    def test_it_goes_on_from_the_rounds_it_ran(self):
        plans = {'lower': [{'value': '17/12'}], 'upper': [{'value': '2'}]}
        self.solve(plans, rounds=1)
        outcome = self.solve(
            {
                'lower': [{
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '9/5'
                }]
            },
            rounds=2)
        self.assertEqual(len(outcome.attempts), 4)
        self.assertEqual(outcome.best['lower']['value'], '3/2')
        # Run again with the rounds done, it runs nothing.
        again = self.solve({}, rounds=2)
        self.assertEqual(again.run_ids, ())

    def test_a_spent_budget_starts_no_further_round(self):
        lines = []
        first = {'lower': [{'value': '17/12'}], 'upper': [{'value': '2'}]}
        # A run reports 3 input and 4 output tokens, 23 weighted: the two
        # runs of the first round spend a budget of 30.
        outcome = self.solve(first, log=lines.append, rounds=2, budget=30)
        self.assertEqual(len(outcome.attempts), 2)
        self.assertEqual(sorted(outcome.best), ['lower', 'upper'])
        self.assertTrue(
            any('the budget of 30 tokens is spent' in line and 'used 46' in line
                for line in lines), lines)
        base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.assertEqual(solve.rounds_run(self.root, f'toy@{QUESTION}', base),
                         1)
        # The next run goes on with the round that is left; a budget that is
        # not spent only says how much was used.
        lines.clear()
        second = {'lower': [{'value': '3/2'}], 'upper': [{'value': '9/5'}]}
        again = self.solve(second, log=lines.append, rounds=2, budget=1000)
        self.assertEqual(len(again.attempts), 4)
        self.assertTrue(
            any('0 of a budget of 1k tokens spent' in line for line in lines),
            lines)

    def test_a_solution_on_the_base_is_the_one_to_beat(self):
        scaffold.new_solution(self.root, QUESTION, 'lower', '3/2', 'someone',
                              'some-model')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'A solution')
        outcome = self.solve({
            'lower': [{
                'value': '17/12'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertNotIn('lower', outcome.best)
        self.assertIn('The best `lower` so far: 3/2',
                      self.solver.tasks['lower'][0])

    def test_a_rename_cannot_hide_a_deletion(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'move': 'agents/roles/modeler.md'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        lower = [a for a in outcome.attempts if a['side'] == 'lower'][0]
        self.assertEqual(lower['outcome'], solve.NOT_VERIFIED)
        self.assertIn('it changes or deletes agents/roles/modeler.md',
                      lower['problems'][0])

    def test_a_link_does_not_count(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'link': True
            }],
            'upper': [{
                'value': '2'
            }]
        })
        lower = [a for a in outcome.attempts if a['side'] == 'lower'][0]
        self.assertIn('as a link or a submodule', ' '.join(lower['problems']))

    def test_a_solver_that_does_not_start_is_its_own_failure(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'raises': True
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertEqual(sorted(outcome.best), ['upper'])
        lower = [a for a in outcome.attempts if a['side'] == 'lower'][0]
        self.assertIn('the Solver did not start', lower['problems'][0])
        with self.assertRaises(OSError):
            self.solve(
                {
                    'lower': [{
                        'raises': True
                    }],
                    'upper': [{
                        'raises': True
                    }]
                },
                rounds=2)
        self.assertEqual(self.branches(),
                         [entry['branch'] for entry in outcome.best.values()])

    def test_a_package_changed_in_a_round_voids_it(self):
        package = self.root / '.lake' / 'packages' / 'pkg'
        package.mkdir(parents=True)
        (package / 'Pkg.lean').write_text('theorem honest : True := trivial\n')
        fake_repo.git(package, 'init', '-q')
        fake_repo.git(package, 'add', '-A')
        fake_repo.git(package, 'commit', '-q', '-m', 'pkg')
        rev = fake_repo.git(package, 'rev-parse', 'HEAD')
        (self.root / 'lake-manifest.json').write_text(
            json.dumps({'packages': [{
                'name': 'pkg',
                'rev': rev
            }]}))
        with (self.root / '.gitignore').open('a') as ignore:
            ignore.write('.lake/\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'packages')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'files of the package pkg are changed'):
            self.solve({
                'lower': [{
                    'value': '17/12',
                    'package': True
                }],
                'upper': [{
                    'value': '2'
                }]
            })
        state = json.loads(
            solve.state_path(self.root, f'toy@{QUESTION}').read_text())
        self.assertEqual({a['outcome'] for a in state['attempts']},
                         {solve.NOT_VERIFIED})
        # Before any Solver, a changed package stops the scheduler at once.
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'not as lake-manifest.json says'):
            self.solve({}, rounds=2)

    def test_the_options_and_the_work_tree_are_checked(self):
        with self.assertRaises(pipeline.PipelineError):
            self.solve({}, solvers=0)
        with self.assertRaisesRegex(pipeline.PipelineError, 'a budget'):
            self.solve({}, budget=0)
        (self.root / 'README.md').write_text('changed\n')
        with self.assertRaises(Exception):
            self.solve({})


class ConjectureTest(SolveTest):
    """The scheduler on a conjecture: it stops once it is settled."""

    kind = 'conjecture'

    def test_each_direction_gets_a_solver_and_the_best_is_kept(self):
        outcome = self.solve({
            'proof': [{}],
            'refutation': [{
                'proves': False
            }]
        },
                             rounds=3)
        self.assertEqual(sorted(outcome.best), ['proof'])
        # Settled in the first round: no second.
        self.assertEqual(len(outcome.attempts), 2)

    def test_proved_both_ways_is_reported(self):
        outcome = self.solve({'proof': [{}], 'refutation': [{}]})
        self.assertEqual(outcome.best, {})
        self.assertIn('both proved and refuted', outcome.crossing)

    # The bound's own cases do not apply.
    test_an_unproved_attempt_does_not_count = None
    test_an_attempt_that_changes_another_file_does_not_count = None
    test_a_run_that_fails_or_commits_nothing_does_not_count = None
    test_the_next_round_is_told_and_must_beat_the_best = None
    test_more_solvers_than_directions_share_the_directions = None
    test_sides_that_cross_are_not_kept = None
    test_it_goes_on_from_the_rounds_it_ran = None
    test_a_spent_budget_starts_no_further_round = None
    test_a_solution_on_the_base_is_the_one_to_beat = None
    test_a_rename_cannot_hide_a_deletion = None
    test_a_link_does_not_count = None
    test_a_solver_that_does_not_start_is_its_own_failure = None
    test_a_package_changed_in_a_round_voids_it = None
    test_what_was_searched_is_kept_and_told = None


def _closing():
    return solve.closing_lines('Done.\n**ATTEMPT:** proved 3/2\nMETHOD: x\n'
                               'OBSTACLE: none\n')


class LintTest(unittest.TestCase):
    """The gate's Lean lint, run before anything is built."""

    def test_a_tree_without_the_gate_is_not_linted(self):
        with tempfile.TemporaryDirectory() as name:
            self.assertEqual(
                solve_checks.lint_problems(pathlib.Path(name), 'a', 'b', 'c',
                                           {}), [])

    def test_what_the_lint_rejects_does_not_count(self):
        with tempfile.TemporaryDirectory() as name:
            gate = pathlib.Path(name) / 'ci' / 'gate'
            gate.mkdir(parents=True)
            (gate.parent / '__init__.py').write_text('')
            (gate / '__init__.py').write_text('')
            (gate / 'lean_lint.py').write_text(
                'import sys\nprint("Lean files of a pull request.")\n'
                'print("FAIL: these Lean files hold what the strict rules '
                'forbid")\nsys.exit(1)\n')
            found = solve_checks.lint_problems(
                pathlib.Path(name), 'a', 'b', 'c',
                {'PATH': os.environ.get('PATH', '')})
        self.assertEqual(len(found), 1)
        self.assertIn('the Lean lint rejects it', found[0])
        self.assertIn('FAIL', found[0])


class ClosingTest(unittest.TestCase):
    """The lines that end a Solver's run."""

    def test_the_lines_are_read_with_or_without_bold(self):
        self.assertEqual(_closing(), {
            'ATTEMPT': 'proved 3/2',
            'METHOD': 'x',
            'OBSTACLE': 'none'
        })
        self.assertEqual(
            solve.closing_lines('ATTEMPT: failed\n**SEARCHED:** n <= 4; '
                                'by hand; none\n')['SEARCHED'],
            'n <= 4; by hand; none')

    def test_a_proof_beats_nothing_that_settles(self):
        self.assertFalse(solve.beats('proof', None, [None]))
        self.assertTrue(solve.beats('lower', '3/2', ['17/12']))
        self.assertFalse(solve.beats('lower', '17/12', ['17/12']))
        self.assertTrue(solve.beats('upper', '9/5', ['2']))


if __name__ == '__main__':
    unittest.main()
