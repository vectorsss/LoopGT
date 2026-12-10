"""Tests for loopgt.pipelines.solve_advice, and for the rounds of the
scheduler that start with an Advisor.

As in ``solve_test``, the Solvers, the planner and the Advisor are scripted
and Lean is a stand-in; git, the work trees and the runs are real.
"""

import datetime
import json
import pathlib
import types
import unittest

from loopgt.launcher import run_record
from loopgt.pipelines import solve
from loopgt.pipelines import solve_advice
from loopgt.pipelines import solve_briefs
from tests import fake_repo
from tests.pipelines import solve_test

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
QUESTION = solve_test.QUESTION
UNIT = f'toy@{QUESTION}'
route = solve_test.route

_HELD = {'outcome': 'verified', 'side': 'lower'}
_FAILED = {'outcome': 'not verified', 'side': 'upper', 'run_id': 'r2'}
# A Solver that did not start leaves an attempt without a run.
_NOT_STARTED = {'outcome': 'not verified', 'side': 'upper', 'run_id': None}


class WantedTest(unittest.TestCase):
    """Which rounds are worth an Advisor."""

    def test_nothing_to_read_or_nothing_that_failed_is_not(self):
        self.assertFalse(solve_advice.wanted([], 0))
        self.assertFalse(solve_advice.wanted([_HELD, _HELD], 0))
        # What an Advisor has read does not ask for another.
        self.assertFalse(solve_advice.wanted([_FAILED, _HELD], 1))
        self.assertFalse(solve_advice.wanted([_FAILED], 3))

    def test_an_unread_attempt_that_did_not_hold_is(self):
        self.assertTrue(solve_advice.wanted([_HELD, _FAILED], 0))
        self.assertTrue(solve_advice.wanted([_FAILED, _HELD, _FAILED], 1))
        self.assertEqual(solve_advice.unread([_FAILED, _HELD, _FAILED], 1),
                         [_HELD, _FAILED])

    def test_an_attempt_that_did_not_start_asks_for_none(self):
        self.assertFalse(solve_advice.wanted([_HELD, _NOT_STARTED], 0))
        # It is read with the next attempt that ran and did not hold.
        self.assertTrue(solve_advice.wanted([_NOT_STARTED, _FAILED], 0))
        self.assertEqual(solve_advice.unread([_NOT_STARTED, _FAILED], 0),
                         [_NOT_STARTED, _FAILED])


class ParseTest(unittest.TestCase):
    """The form of an advice."""

    def test_an_advice_with_its_form(self):
        found, problems = solve_advice.parse({
            'notes': [' Import only\nwhat the proof uses. ', 'Commit early.'],
            'suggestions': ['The role file does not say X (attempt 3).']
        })
        self.assertEqual(problems, [])
        self.assertEqual(
            found,
            solve_advice.Advice(
                ('Import only what the proof uses.', 'Commit early.'),
                ('The role file does not say X (attempt 3).',)))

    def test_no_note_and_no_suggestion_is_an_advice(self):
        for advice in ({
                'notes': []
        }, {
                'notes': [],
                'suggestions': None
        }, {
                'notes': [],
                'suggestions': []
        }):
            with self.subTest(advice=advice):
                self.assertEqual(solve_advice.parse(advice),
                                 (solve_advice.Advice(()), []))

    def test_what_is_no_advice(self):
        for advice in (None, [], {}, {'notes': 'none'}, 'text'):
            with self.subTest(advice=advice):
                self.assertEqual(solve_advice.parse(advice), (None, [
                    'the advice is not an object with a list '
                    '"notes"'
                ]))

    def test_a_few_short_notes_and_suggestions(self):
        cases = (
            ({
                'notes': ['a'] * (solve_advice.MOST_NOTES + 1)
            }, '"notes" is not a list of at most 5 texts'),
            ({
                'notes': ['n' * 401]
            }, '"notes" is not a list'),
            ({
                'notes': ['fine', '  ']
            }, '"notes" is not a list'),
            ({
                'notes': ['fine', 3]
            }, '"notes" is not a list'),
            # What JSON lets through and no file or brief takes: half of a
            # surrogate pair, a control character.
            ({
                'notes': ['bad \ud83d note']
            }, '"notes" is not a list'),
            ({
                'notes': ['an escape \x1b[2J']
            }, '"notes" is not a list'),
            ({
                'notes': [],
                'suggestions': ['nul \x00']
            }, '"suggestions" is not a list'),
            ({
                'notes': [],
                'suggestions': ['s'] * (solve_advice.MOST_SUGGESTIONS + 1)
            }, '"suggestions" is not a list of at most 3 texts'),
            ({
                'notes': [],
                'suggestions': 'one'
            }, '"suggestions" is not a list'),
        )
        for advice, expected in cases:
            with self.subTest(advice=advice):
                found, problems = solve_advice.parse(advice)
                self.assertIsNone(found)
                self.assertTrue(
                    any(expected in problem for problem in problems), problems)
        # The longest that passes.
        found, problems = solve_advice.parse({
            'notes': ['n' * 400] * solve_advice.MOST_NOTES,
            'suggestions': ['s' * 800] * solve_advice.MOST_SUGGESTIONS
        })
        self.assertEqual(problems, [])
        self.assertEqual(len(found.notes), 5)


class TaskTest(unittest.TestCase):
    """What the Advisor is asked."""

    def test_the_task(self):
        challenge = types.SimpleNamespace(unit=UNIT)
        attempts = [{
            'number': 3,
            'round': 2,
            'side': 'upper',
            'run_id': 'r3',
            'outcome': 'not verified',
            'value': '9/5',
            'problems': ['it changes Lemmas/A.lean', 'x' * 2000],
            'said': 'failed',
            'method': 'LP duality',
            'obstacle': 'the dual is unbounded',
            'searched': ''
        }]
        text = solve_advice.task(challenge, attempts, ['Commit early.'])
        self.assertIn(f'the challenge `{UNIT}` on the process', text)
        self.assertIn(
            f'This run advises: follow `{solve_advice.PROMPT}`, not '
            '`agents/prompts/research_loop.md`', text)
        self.assertIn(
            '*   Attempt 3, round 2, `upper`, run `r3`: not verified, 9/5.',
            text)
        self.assertIn(
            '    *   Problems that the scheduler recorded: it changes '
            'Lemmas/A.lean; xxx', text)
        # A long account of the problems is cut.
        self.assertIn('xxx...\n', text)
        self.assertNotIn('x' * 1500, text)
        self.assertIn('    *   `OBSTACLE`: the dual is unbounded', text)
        self.assertNotIn('`SEARCHED`', text)
        self.assertIn(
            'The notes that the Solvers get now, which yours replace:\n\n'
            '*   Commit early.', text)
        self.assertIn(f'{solve_advice.NAME} in your run directory', text)
        self.assertIn('The Solvers get no notes yet.',
                      solve_advice.task(challenge, attempts, []))

    def test_the_prompt_shows_the_form_that_is_checked(self):
        prompt = (_REPO_ROOT / solve_advice.PROMPT).read_text('utf-8')
        self.assertIn(f'`{solve_advice.NAME}`', prompt)
        example = json.loads(prompt.split('```json\n')[1].split('```')[0])
        found, problems = solve_advice.parse(example)
        self.assertEqual(problems, [])
        self.assertEqual((len(found.notes), len(found.suggestions)), (1, 1))
        # The limits that it names are the ones that are checked.
        self.assertIn('At most five notes', prompt)
        self.assertEqual(solve_advice.MOST_NOTES, 5)
        self.assertIn('`suggestions`: at most three', prompt)
        self.assertEqual(solve_advice.MOST_SUGGESTIONS, 3)
        # An empty list removes the notes, and the prompt says when to
        # write one.
        self.assertIn(
            'An empty list is\n    the right answer only when no note is in '
            'force or none still holds.', prompt)
        self.assertIn('at most 400 characters', prompt)
        self.assertIn('at most 800 characters', prompt)

    def test_the_procedure_of_the_role_names_the_prompt(self):
        procedure = (_REPO_ROOT / 'agents' / 'prompts' /
                     f'{solve_advice.ADVISOR_ROLE}.md').read_text('utf-8')
        self.assertIn(f'`{solve_advice.PROMPT}`', procedure)


class NotesTest(fake_repo.TestCase):
    """The file of the notes in force."""

    def setUp(self):
        super().setUp()
        self.file = solve_advice.path(solve.state_path(self.root, UNIT))

    def test_where_they_are_kept(self):
        self.assertEqual(self.file,
                         self.root / 'runs' / 'solve' / f'{UNIT}.advice.md')

    def test_they_are_written_and_read_back(self):
        self.assertEqual(solve_advice.notes(self.file), [])
        solve_advice.write(self.file, UNIT, 'r9', ['First.', 'Second.'])
        text = self.file.read_text()
        self.assertIn(f'# Notes on the process for the Solvers of {UNIT}', text)
        self.assertIn("the Advisor's run r9", text)
        self.assertIn('the first 5 items of this list', text)
        self.assertEqual(solve_advice.notes(self.file), ['First.', 'Second.'])

    def test_an_advice_without_notes_removes_them(self):
        solve_advice.write(self.file, UNIT, 'r9', ['First.'])
        solve_advice.write(self.file, UNIT, 'r10', [])
        self.assertFalse(self.file.exists())
        # And without a file there is nothing to remove.
        solve_advice.write(self.file, UNIT, 'r11', [])
        self.assertEqual(solve_advice.notes(self.file), [])

    def test_a_person_may_edit_them(self):
        self.file.parent.mkdir(parents=True)
        self.file.write_text('# Mine\n\nSome prose.\n\n---\n**No item.**\n'
                             '- Use   the cache.\n'
                             '*   ' + 'n' * 500 + '\n*\n' +
                             ''.join(f'* note {i}\n' for i in range(9)))
        found = solve_advice.notes(self.file)
        self.assertEqual(found[0], 'Use the cache.')
        self.assertEqual(len(found[1]), 400)
        self.assertTrue(found[1].endswith('...'))
        self.assertEqual(len(found), solve_advice.MOST_NOTES)
        self.assertEqual(found[2], 'note 0')

    def test_what_an_editor_leaves_in_the_file(self):
        self.file.parent.mkdir(parents=True)
        # A byte order mark before the first item, rules of Markdown, and a
        # byte that is no UTF-8.
        self.file.write_bytes('\ufeff* First.\n- - -\n* * *\n***\n'.encode() +
                              b'- Caf\xe9 is closed.\n')
        self.assertEqual(solve_advice.notes(self.file),
                         ['First.', 'Caf\ufffd is closed.'])
        # A folder in the file's place holds no notes.
        self.file.unlink()
        self.file.mkdir()
        self.assertEqual(solve_advice.notes(self.file), [])

    def test_an_advice_that_does_not_parse_is_none(self):
        folder = self.root / 'runs' / 'r9'
        folder.mkdir(parents=True)
        self.assertIsNone(solve_advice.read(self.root, 'r9'))
        for text in ('no JSON', '[' * 100000):
            with self.subTest(text=text[:10]):
                (folder / solve_advice.NAME).write_text(text)
                self.assertIsNone(solve_advice.read(self.root, 'r9'))
        (folder / solve_advice.NAME).write_text('{"notes": []}')
        self.assertEqual(solve_advice.read(self.root, 'r9'), {'notes': []})

    def test_the_suggestions_are_appended_for_the_owner(self):
        day = datetime.date(2026, 12, 10)
        solve_advice.suggest(self.root, UNIT, 'r9', [], today=day)
        file = self.root / solve_advice.SUGGESTIONS
        self.assertFalse(file.exists())
        solve_advice.suggest(self.root,
                             UNIT,
                             'r9', ['Say X in the role.'],
                             today=day)
        solve_advice.suggest(self.root, UNIT, 'r12', ['A.', 'B.'], today=day)
        text = file.read_text()
        self.assertEqual(text.count('# Suggestions of the Advisors'), 1)
        self.assertIn(
            f'\n## 2026-12-10: {UNIT}, run r9\n\n*   Say X in the role.\n',
            text)
        self.assertIn(f'\n## 2026-12-10: {UNIT}, run r12\n\n*   A.\n*   B.\n',
                      text)

    def test_a_brief_has_the_notes_as_advice(self):
        challenge = types.SimpleNamespace(unit=UNIT)
        plain = solve_briefs.brief(challenge, 'upper', {}, [])
        self.assertNotIn('Notes on the process', plain)
        text = solve_briefs.brief(challenge,
                                  'upper', {}, [],
                                  noted=['First.', 'Second.'])
        self.assertIn(
            'Notes on the process for the Solvers of this challenge, from an '
            'Advisor that read earlier attempts or from the operator '
            f'(`{solve_advice.PROMPT}`):\n\n*   First.\n*   Second.\n', text)
        # Nothing checks what a note says, and the brief does not say
        # otherwise.
        self.assertIn(
            'They are advice on how to work, not an order, and nobody checked '
            'them. A note is asked to say nothing about the mathematics: '
            'where one does, it carries no weight.', text)
        # The run's own instructions stay last.
        self.assertLess(text.index('Notes on the process'),
                        text.index('In this run: one solution'))


_FAILS = {'value': '9/5', 'proves': False, 'obstacle': 'the build ran out'}


class AdvisedRoundTest(fake_repo.TestCase):
    """The scheduler with an Advisor, on the toy challenge, a bound with two
    sides."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.write_solvable(self.root)
        fake_repo.init_git(self.root)
        self.lean = solve_test.ProvedTheorems()
        self.solver = None
        self.advisor = None
        self.planner = None
        self.lines = []
        self.file = solve_advice.path(solve.state_path(self.root, UNIT))

    def solve(self, plans, advices, routes=(), **options) -> solve.SolveOutcome:
        """Runs the scheduler with a scripted Solver, a scripted Advisor
        that writes ``advices``, one a run, and a scripted planner that
        writes ``routes`` likewise."""
        self.solver = solve_test.ScriptedSolver(self.lean, plans)
        # A callable in the place of the advices plays the Advisor itself.
        self.advisor = (advices if callable(advices) else
                        solve_test.ScriptedAdvisor(advices))
        self.planner = solve_test.ScriptedPlanner(routes)
        options.setdefault('rounds', 2)
        options.setdefault('planning', False)
        options.setdefault('advisor', True)
        return solve.solve(self.root,
                           'toy',
                           QUESTION,
                           solve.SolveOptions(**options),
                           environ=fake_repo.ENVIRON,
                           executor=fake_repo.reporting(
                               solve_test.agents(self.solver, self.planner,
                                                 self.advisor)),
                           runner_factory=lambda env: self.lean,
                           git_runner=fake_repo.git_runner,
                           log=self.lines.append)

    def logged(self, text: str) -> bool:
        """Whether the scheduler logged a line with the text."""
        return any(text in line for line in self.lines)

    def test_rounds_whose_attempts_all_held_have_no_advisor(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            }, [])
        self.assertEqual(self.advisor.tasks, [])
        self.assertEqual(outcome.advice, ())
        self.assertFalse(self.file.exists())
        self.assertNotIn('Notes on the process',
                         '\n'.join(self.solver.tasks['upper']))

    def test_a_round_after_a_failed_attempt_is_advised(self):
        advice = {
            'notes': ['Two builds ran out: import only what the proof uses.'],
            'suggestions': ['The Solver role does not name the time limit.']
        }
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            }, [advice])
        # Nothing to read before the first round; one run before the second,
        # and none after the last.
        self.assertEqual(len(self.advisor.tasks), 1)
        task = self.advisor.tasks[0]
        self.assertRegex(
            task, r'\*   Attempt 2, round 1, `upper`, run `[^`]+`: not '
            r'verified, 9/5\.\n    \*   Problems that the scheduler recorded: ')
        self.assertIn('    *   `OBSTACLE`: the build ran out', task)
        # It reads the attempts that held too: they are since the last
        # advice.
        self.assertRegex(
            task, r'\*   Attempt 1, round 1, `lower`, run '
            r'`[^`]+`: verified, 17/12\.')
        self.assertIn('The Solvers get no notes yet.', task)
        # Every later brief has the notes, in both directions.
        for side in ('lower', 'upper'):
            first, second = self.solver.tasks[side]
            self.assertNotIn('Notes on the process', first)
            self.assertIn(
                '*   Two builds ran out: import only what the '
                'proof uses.', second)
        # The run is recorded with the round that it starts.
        self.assertEqual(len(outcome.advice), 1)
        kept = outcome.advice[0]
        self.assertEqual((kept['round'], kept['notes']), (2, advice['notes']))
        self.assertIn(kept['run_id'], outcome.run_ids)
        self.assertEqual(solve_advice.notes(self.file), advice['notes'])
        self.assertIn('*   The Solver role does not name the time limit.',
                      (self.root / solve_advice.SUGGESTIONS).read_text())
        self.assertTrue(
            self.logged('left 1 note(s) on the process and 1 suggestion(s)'))
        # The work tree is as clean as it was: the next command starts.
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_the_next_advice_replaces_the_notes(self):
        self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }, {
                    'value': '8/5'
                }],
                'upper': [
                    _FAILS, {
                        **_FAILS, 'obstacle': 'a lint rule'
                    }, {
                        'value': '2'
                    }
                ]
            }, [{
                'notes': ['First note.']
            }, {
                'notes': ['Second note.']
            }],
            rounds=3)
        first, second = self.advisor.tasks[0], self.advisor.tasks[1]
        # The second Advisor reads the notes in force and the attempts that
        # the first did not read, and no others.
        self.assertIn(
            'The notes that the Solvers get now, which yours '
            'replace:\n\n*   First note.', second)
        self.assertIn('`OBSTACLE`: a lint rule', second)
        self.assertNotIn('`OBSTACLE`: the build ran out', second)
        self.assertIn('`OBSTACLE`: the build ran out', first)
        briefs = self.solver.tasks['upper']
        self.assertIn('*   First note.', briefs[1])
        self.assertIn('*   Second note.', briefs[2])
        self.assertNotIn('First note.', briefs[2])

    def test_an_advice_without_notes_removes_those_in_force(self):
        self.file.parent.mkdir(parents=True)
        self.file.write_text('*   A note from before.\n')
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            }, [{
                'notes': []
            }])
        first, second = self.solver.tasks['upper']
        # A note that a person left is in force from the first round.
        self.assertIn('*   A note from before.', first)
        self.assertIn('*   A note from before.', self.advisor.tasks[0])
        self.assertNotIn('Notes on the process', second)
        self.assertFalse(self.file.exists())
        self.assertEqual(outcome.advice[0]['notes'], [])

    def test_an_advice_that_fails_its_check_keeps_the_notes(self):
        self.file.parent.mkdir(parents=True)
        self.file.write_text('*   A note from before.\n')
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }, {
                    'value': '8/5'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            }, [{
                'notes': ['n'] * 6
            }, 'no JSON', {
                'notes': ['A new note.']
            }],
            rounds=2)
        self.assertTrue(
            self.logged('is not used: "notes" is not a list of at most 5'))
        self.assertIn('*   A note from before.', self.solver.tasks['upper'][1])
        # The run is recorded, with no notes of its own, and counts.
        self.assertEqual([entry['notes'] for entry in outcome.advice], [None])
        self.assertIn(outcome.advice[0]['run_id'], outcome.run_ids)
        # The next round asks again, though its own attempts all held, and
        # so does the one after, until an advice passes.
        later = self.solve(
            {
                'lower': [{
                    'value': '8/5'
                }],
                'upper': [{
                    'value': '9/5'
                }]
            }, ['no JSON', {
                'notes': ['A new note.']
            }],
            rounds=3)
        self.assertEqual(len(self.advisor.tasks), 1)
        self.assertIn('`OBSTACLE`: the build ran out', self.advisor.tasks[0])
        self.assertTrue(
            self.logged('the advice is not an object with a list "notes"'))
        self.assertEqual([entry['notes'] for entry in later.advice],
                         [None, None])
        last = self.solve({
            'lower': [_FAILS],
            'upper': [_FAILS]
        }, [{
            'notes': ['A new note.']
        }],
                          rounds=4)
        self.assertIn('`OBSTACLE`: the build ran out', self.advisor.tasks[0])
        self.assertIn('*   A new note.', self.solver.tasks['upper'][0])
        self.assertEqual(last.advice[-1]['notes'], ['A new note.'])

    def test_an_advisor_that_fails_leaves_the_round_running(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            }, [None])
        self.assertTrue(self.logged('no new advice for this round, since'))
        self.assertTrue(self.logged('ended with status "failed"'))
        self.assertEqual(len(outcome.attempts), 4)
        self.assertEqual(outcome.best['upper']['value'], '2')
        self.assertEqual([entry['notes'] for entry in outcome.advice], [None])
        self.assertFalse(self.file.exists())

    def test_an_advisor_that_cannot_start_leaves_the_round_running(self):

        def not_installed(argv, cwd, env, stdin):
            raise run_record.AgentNotFoundError('no agent on PATH')

        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            },
            not_installed,
            planning=False)
        self.assertTrue(
            self.logged('no new advice for this round, since the Advisor did '
                        'not run: no agent on PATH'))
        self.assertEqual(len(outcome.attempts), 4)
        self.assertEqual(outcome.best['upper']['value'], '2')
        # No run, so nothing is recorded, and the next round would ask
        # again.
        self.assertEqual(outcome.advice, ())
        state = json.loads(solve.state_path(self.root, UNIT).read_text())
        self.assertFalse(state.get('advised'))
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_notes_that_cannot_be_kept_leave_the_run_recorded(self):
        # A folder is in the place of the notes' file.
        self.file.mkdir(parents=True)
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            }, [{
                'notes': ['Commit early.']
            }])
        self.assertTrue(
            self.logged('is not used, since its notes could not be kept'))
        self.assertEqual(len(outcome.attempts), 4)
        self.assertNotIn('Notes on the process', self.solver.tasks['upper'][1])
        # The run is recorded and counts, with no notes in force, and the
        # attempts wait for the next Advisor.
        self.assertEqual([entry['notes'] for entry in outcome.advice], [None])
        self.assertIn(outcome.advice[0]['run_id'], outcome.run_ids)
        state = json.loads(solve.state_path(self.root, UNIT).read_text())
        self.assertFalse(state.get('advised'))

    def test_suggestions_that_cannot_be_kept_leave_the_notes_in_force(self):
        # A folder is in the place of the owner's file.
        (self.root / solve_advice.SUGGESTIONS).mkdir(parents=True)
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            }, [{
                'notes': ['Commit early.'],
                'suggestions': ['Say X in the role.']
            }])
        self.assertTrue(self.logged('the suggestions of run'))
        self.assertTrue(self.logged('could not be kept'))
        self.assertIn('*   Commit early.', self.solver.tasks['upper'][1])
        self.assertEqual(outcome.advice[0]['notes'], ['Commit early.'])
        state = json.loads(solve.state_path(self.root, UNIT).read_text())
        self.assertEqual(state['advised'], 2)

    def test_an_advisors_run_counts_for_the_budget(self):
        # A run reports 23 weighted tokens (``solve_test``): the two
        # Solvers of the first round leave a budget of 60 unspent, and the
        # Advisor's run with those of the second round spends it.
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }, {
                    'value': '8/5'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            }, [{
                'notes': ['Commit early.']
            }],
            rounds=3,
            budget=100)
        self.assertEqual(len(outcome.attempts), 4)
        self.assertEqual(len(outcome.run_ids), 5)
        self.assertTrue(self.logged('the budget of 100 tokens is spent'),
                        self.lines)
        self.assertTrue(self.logged('used 115'), self.lines)

    def test_the_roles_that_are_checked_before_the_first_round(self):
        # An Advisor is a Researcher, with a planner or without one.
        # pylint: disable=protected-access
        self.assertEqual(solve._roles(solve.SolveOptions(planning=False)),
                         (solve.SOLVER_ROLE,))
        for options in (solve.SolveOptions(planning=False, advisor=True),
                        solve.SolveOptions(planning=True, advisor=True),
                        solve.SolveOptions(planning=True)):
            with self.subTest(options=options):
                self.assertEqual(solve._roles(options),
                                 (solve.SOLVER_ROLE, solve_advice.ADVISOR_ROLE))

    def test_a_command_run_again_starts_with_an_advisor(self):
        plans = {'lower': [{'value': '17/12'}], 'upper': [_FAILS]}
        self.solve(plans, [], rounds=1)
        # Nothing runs after the last round.
        self.assertEqual(self.advisor.tasks, [])
        self.solve({
            'lower': [{
                'value': '3/2'
            }],
            'upper': [{
                'value': '2'
            }]
        }, [{
            'notes': ['Commit early.']
        }],
                   rounds=2)
        self.assertEqual(len(self.advisor.tasks), 1)
        self.assertIn('*   Commit early.', self.solver.tasks['upper'][0])

    def test_the_advisor_runs_before_the_planner_of_its_round(self):
        plan = {'routes': [route('lower', 'Cycles'), route('upper', 'Duals')]}
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            }, [{
                'notes': ['Commit early.']
            }], [plan],
            planning=True)
        self.assertEqual((len(self.advisor.tasks), len(self.planner.tasks)),
                         (1, 1))
        advised, planned = outcome.advice[0], outcome.plans[0]
        self.assertEqual((advised['round'], planned['round']), (2, 2))
        self.assertLess(outcome.run_ids.index(advised['run_id']),
                        outcome.run_ids.index(planned['run_id']))
        brief = self.solver.tasks['upper'][1]
        self.assertIn('Route for this run', brief)
        self.assertIn('*   Commit early.', brief)

    def test_without_the_option_no_advisor_runs(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [_FAILS, {
                    'value': '2'
                }]
            }, [],
            advisor=False)
        self.assertEqual(self.advisor.tasks, [])
        self.assertEqual(outcome.advice, ())
        self.assertEqual(solve.SolveOptions().advisor, False)

    def test_the_rounds_that_may_have_an_advisor(self):
        challenge = types.SimpleNamespace(unit=UNIT)
        base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        # Before any attempt: every round but the first.
        self.assertEqual(solve.rounds_advised(self.root, challenge, base, 3), 2)
        self.assertEqual(solve.rounds_advised(self.root, challenge, base, 1), 0)
        self.solve({
            'lower': [{
                'value': '17/12'
            }],
            'upper': [_FAILS]
        }, [],
                   rounds=1)
        # A failed attempt waits: the next round has one too.
        self.assertEqual(solve.rounds_advised(self.root, challenge, base, 3), 2)
        self.assertEqual(solve.rounds_advised(self.root, challenge, base, 1), 0)


if __name__ == '__main__':
    unittest.main()
