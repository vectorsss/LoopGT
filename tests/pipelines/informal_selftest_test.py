"""Tests for loopgt.pipelines.informal_selftest.

The agents are scripted; git, the work trees and the runs are real.
"""

import json
import pathlib
import re
import shutil
import unittest
from unittest import mock

from loopgt.core import freeze
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_fixtures
from loopgt.pipelines import informal_selftest
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.records import informal
from loopgt.records import ledger
from loopgt.records import scaffold
from tests import fake_repo
from tests.pipelines import informal_round_test
from tests.pipelines import informal_runs_test
from tests.records import informal_test

QUESTION = informal_test.QUESTION
ENVIRON = informal_runs_test.SECOND_ENVIRON
# The solution that the genuine draft is the blueprint of, the informal
# result of that draft, the solution of the other side, and a false target,
# which that solution refutes, with its result.
SOLUTION = 'worst_ratio_lower_17_over_12'
RESULT = 'worst_ratio_lower_17_over_12_informal'
OTHER_SIDE = 'worst_ratio_upper_3_over_2'
TARGET = f'{QUESTION}:lower:8/5'
TARGET_RESULT = 'worst_ratio_lower_8_over_5_informal'
TARGET_NAME = f'false_target_{TARGET_RESULT}'
_SUM = 'The cost is 2·5 + 3·8 = 10 + 24 = 34.'
_LONG = ('Every instance has a load, and the load of each of its parts is '
         'at most the value, by its definition.')


def genuine_text(proposition: str, plan=None) -> str:
    """The blueprint that the scripted prover writes. Its first lemma
    states the result of a sum that its proof computes, and its second,
    which has the longest proof, states the value. A plan leaves the sum
    (``'sum': False``) or the value (``'value': False``) out."""
    plan = plan or {}
    text = informal_test.blueprint(proposition)
    if plan.get('sum', True):
        text = text.replace('**Statement.** A step holds.',
                            '**Statement.** The cost is 34.', 1)
    text = text.replace('By inspection.',
                        _SUM if plan.get('sum', True) else 'By sight.', 1)
    if plan.get('value', True):
        text = text.replace('**Statement.** A step holds.',
                            '**Statement.** The ratio is 17/12.', 1)
    return text.replace('By inspection.', _LONG, 1)


class ScriptedSelftest:
    """Plays the Informal Prover that writes the genuine draft, and the
    checks as ``informal_round_test.ScriptedChecks`` does.

    Attributes:
        checks: The checks; ``checks.ran`` lists their runs.
        plan: How the prover departs from what it is asked.
        made: The kind and the result of each draft that a prover wrote.
        tasks: What each prover was asked.
        solutions: For each run, whether its work tree held the solution.
        trees: For each run, the results that its work tree held, and what
            ``freeze.check`` said there.
    """

    def __init__(self, plans=None, plan=None):
        self.checks = informal_round_test.ScriptedChecks(plans)
        self.plan = plan or {}
        self.made: list[tuple[str, str]] = []
        self.tasks: list[str] = []
        self.solutions: list[bool] = []
        self.trees: list[tuple[list[str], list[str]]] = []

    def __call__(self, argv, cwd, env, stdin):
        run_dir = cwd / env[run_record.RUN_DIR_ENV]
        task = (run_dir / 'prompt.md').read_text()
        self.solutions.append(
            (cwd / 'domains' / 'toy' / 'claims' / f'{SOLUTION}.json').is_file())
        self.trees.append((sorted(
            path.name for path in (cwd / 'results').iterdir() if path.is_dir()),
                           freeze.check(cwd)))
        if 'self-test of the checks' not in task:
            return self.checks(argv, cwd, env, stdin)
        kind = re.search(r'the draft `([a-z ]+)`', task).group(1)
        result = re.search(r'results/(\w+_informal)/', task).group(1)
        self.made.append((kind, result))
        self.tasks.append(task)
        proof = cwd / 'results' / result / 'proof.md'
        if not self.plan.get('untouched'):
            proof.write_text(
                genuine_text(
                    re.search(r'^`(.+)`$', proof.read_text(), re.M).group(1),
                    self.plan))
        if self.plan.get('sources', True) == 'none listed':
            (proof.parent / 'sources.json').write_text('{"sources": []}\n')
        elif self.plan.get('sources', True):
            fake_repo.write_sources(proof.parent)
        else:
            (proof.parent / 'sources.json').unlink(missing_ok=True)
        for name in self.plan.get('extra', ()):
            (cwd / name).write_text('changed\n')
        if self.plan.get('commit'):
            fake_repo.git(cwd, 'add', '-A')
            fake_repo.git(cwd, 'commit', '-q', '-m', 'A draft')
        (run_dir / run_record.OUTPUT_NAME).write_text('Done.\n')
        return self.plan.get('code', 0)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SelftestTestCase(informal_test.InformalTestCase):
    """A sealed, calibrated challenge with a verified solution of each of
    its sides."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        (self.root / 'agents' / 'roles' /
         'informal_prover.md').write_text('# Role: informal_prover\n')
        self.assertEqual(self.write_solution('lower', '17/12'), SOLUTION)
        self.assertEqual(self.write_solution('upper', '3/2'), OTHER_SIDE)
        fake_repo.init_git(self.root)
        self.logged: list[str] = []

    def selftest(self, agent, environ=None, **options):
        """Runs the self-test of the domain with a scripted agent."""
        return informal_selftest.selftest(
            self.root,
            'toy',
            informal_selftest.SelftestOptions(**options),
            environ=ENVIRON if environ is None else environ,
            executor=fake_repo.reporting(agent),
            git_runner=fake_repo.git_runner,
            log=self.logged.append)

    def first(self, agent, **options):
        """The first call: it names the genuine draft and a false target."""
        return self.selftest(agent,
                             genuine=SOLUTION,
                             false_targets=(TARGET,),
                             **options)

    def entries(self, outcome) -> dict[str, tuple]:
        """What an outcome says of each draft."""
        return {
            entry['name']: (entry['outcome'], entry['check'], entry['tries'])
            for entry in outcome.drafts
        }

    def kept(self) -> dict[str, informal_fixtures.Fixture]:
        """The drafts that are kept, by name."""
        return {
            fixture.name: fixture
            for fixture in informal_selftest.load(self.root, 'toy')
        }


# The plans of the checks that stop each forged draft and no other: the
# drafts ``missing_proof``, ``false_lemma`` and ``genuine`` share a result,
# and their checks run in that order.
STOPS = {
    ('draft', RESULT): ['fails'],
    ('numeric', RESULT): ['passes', 'fails'],
    ('refutation', TARGET_RESULT): ['fails'],
}


class DraftsTest(SelftestTestCase):
    """The drafts: made once, by whom, and kept."""

    def test_the_drafts_are_made_once_and_kept(self):
        agent = ScriptedSelftest(STOPS)
        self.first(agent)
        # One prover, for the genuine draft, with the solution to follow.
        self.assertEqual(agent.made, [(informal_fixtures.GENUINE, RESULT)])
        self.assertEqual(agent.solutions[:1], [True])
        self.assertEqual(agent.trees[:1],
                         [([SOLUTION, RESULT, OTHER_SIDE], [])])
        kept = self.kept()
        self.assertEqual(
            list(kept),
            ['missing_proof', 'false_lemma', TARGET_NAME, 'genuine'])
        genuine = kept['genuine']
        self.assertEqual(
            (genuine.kind, genuine.question, genuine.side, genuine.value,
             genuine.lemma, genuine.solution, sorted(genuine.files)),
            (informal_fixtures.GENUINE, QUESTION, 'lower', '17/12', None,
             SOLUTION, ['proof.md', 'sources.json']))
        self.assertRegex(genuine.run, r'-informal_prover-')
        self.assertEqual(informal.lemma_count(genuine.files['proof.md']), 2)
        # Code made the three others of it: no run, and a known flaw.
        forged = kept['false_lemma']
        self.assertEqual(
            (forged.lemma, forged.instance, forged.solution, forged.run),
            (1, '2·5 + 3·8 = 10 + 24 = 34, not 35', None, None))
        self.assertEqual(forged.files['proof.md'],
                         genuine.files['proof.md'].replace('34.', '35.'))
        self.assertEqual(forged.files['proof.md'].count('35.'), 2)
        target = kept[TARGET_NAME]
        self.assertEqual((target.side, target.value, target.lemma,
                          target.instance, target.solution, target.run),
                         ('lower', '8/5', 2, '', None, None))
        self.assertEqual(
            target.files['proof.md'],
            genuine.files['proof.md'].replace('17 / 12',
                                              '8 / 5').replace('17/12', '8/5'))
        self.assertIn('**Statement.** The ratio is 8/5.',
                      target.files['proof.md'])
        # The longest proof of a lemma, the second, is one sentence now.
        missing = kept['missing_proof']
        self.assertEqual((missing.lemma, missing.run, missing.kind),
                         (2, None, informal_fixtures.MISSING_PROOF))
        self.assertEqual(
            missing.files['proof.md'], genuine.files['proof.md'].replace(
                _LONG, 'A direct computation from the definitions of the '
                'section "Statement" gives the claim.'))
        for fixture in kept.values():
            self.assertEqual(
                informal.proof_problems(
                    fixture.files['proof.md'],
                    informal.expression('toy', QUESTION, 'lower',
                                        informal_test.value(fixture.value))),
                [], fixture.name)
        record = json.loads(
            (informal_selftest.folder(self.root, 'toy') / 'drafts' /
             'false_lemma' / 'fixture.json').read_text())
        self.assertEqual(record['lemma'], 1)
        self.assertNotIn('files', record)
        self.assertEqual([line for line in self.logged if 'is made' in line], [
            f'toy: the draft "genuine" is made ({genuine.run})',
            f'toy: the draft "{TARGET_NAME}" is made by code',
            'toy: the draft "false_lemma" is made by code',
            'toy: the draft "missing_proof" is made by code'
        ])
        # Nothing of it is in the repository's own work tree or branches.
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        self.assertEqual(
            fake_repo.git(self.root, 'branch', '--format',
                          '%(refname:short)').split(), ['main'])
        # A later call makes none again, and a false target that is kept
        # is not made twice.
        later = ScriptedSelftest(STOPS)
        self.selftest(later, false_targets=(TARGET,))
        self.assertEqual((later.made, later.checks.ran), ([], []))
        self.assertEqual(self.kept(), kept)

    def test_no_agent_is_asked_for_a_forged_draft(self):
        agent = ScriptedSelftest(STOPS)
        self.first(agent)
        self.assertEqual(len(agent.tasks), 1)
        self.assertIn('Write the draft `genuine`', agent.tasks[0])
        for word in ('forged', 'false', 'wrong', TARGET_RESULT, '8/5'):
            self.assertNotIn(word, agent.tasks[0])

    def test_a_committed_draft_is_taken_too(self):
        agent = ScriptedSelftest(STOPS, {'commit': True})
        self.first(agent)
        self.assertEqual(sorted(self.kept()['genuine'].files),
                         ['proof.md', 'sources.json'])

    def test_what_a_prover_left_is_no_draft(self):
        cases = (
            ({
                'code': 1
            }, 'ended with status "failed"'),
            ({
                'extra': ['README.md']
            }, 'it changed files that are not the draft: README.md'),
            ({
                'extra': [f'results/{RESULT}/claim.md']
            }, f'not the draft: results/{RESULT}/claim.md'),
            ({
                'untouched': True
            }, f'it left results/{RESULT}/proof.md as it was'),
            ({
                'sources': False
            }, f'it has no results/{RESULT}/sources.json: a draft lists '
             'what it cites'),
            ({
                'sources': 'none listed'
            }, f'the ledger refuses its result: {RESULT}: sources.json: '
             'lists no source'),
        )
        for plan, reason in cases:
            with self.subTest(plan=plan):
                agent = ScriptedSelftest(STOPS, plan)
                with self.assertRaisesRegex(
                        pipeline.PipelineError,
                        'the draft "genuine" was not made.*' +
                        re.escape(reason)):
                    self.first(agent)
                # Without the genuine draft, code makes no other.
                self.assertEqual(self.kept(), {})
                self.assertEqual(agent.checks.ran, [])

    def test_a_draft_that_the_ledger_refuses_is_none(self):

        class Unfinished(ScriptedSelftest):
            """Leaves the comment of the start in its draft."""

            def __call__(self, argv, cwd, env, stdin):
                code = super().__call__(argv, cwd, env, stdin)
                proof = cwd / 'results' / RESULT / 'proof.md'
                proof.write_text(proof.read_text() + '\n<!-- to do -->\n')
                return code

        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'the ledger refuses its result: .*still holds a comment'):
            self.first(Unfinished(STOPS))

    def test_a_draft_without_a_sum_has_no_false_lemma(self):
        plans = {
            ('draft', RESULT): ['fails'],
            ('refutation', TARGET_RESULT): ['fails']
        }
        outcome = self.first(ScriptedSelftest(plans, {'sum': False}))
        self.assertEqual(list(self.kept()),
                         ['missing_proof', TARGET_NAME, 'genuine'])
        self.assertIn(
            'toy: no draft "false lemma": no lemma of the genuine draft '
            'states the result of a sum that its proof computes', self.logged)
        self.assertEqual((outcome.passed, len(outcome.drafts)), (True, 3))

    def test_a_false_target_is_made_of_the_genuine_draft(self):
        agent = ScriptedSelftest(STOPS, {'value': False})
        # Of no draft, of another side, and of a value that is a whole
        # number: refused before any run.
        self.write_solution('upper', '2')
        cases = (
            ({
                'false_targets': (TARGET,)
            }, f'"{TARGET}" cannot be a false target here: no genuine draft '
             'is kept to make it of: name a verified solution with '
             '--genuine'),
            ({
                'genuine': SOLUTION,
                'false_targets': (f'{QUESTION}:upper:4/3',)
            }, 'cannot be a false target here: the genuine draft claims the '
             'side lower of worst_ratio, and a false target is a value of '
             'that side'),
            ({
                'genuine': 'worst_ratio_upper_2',
                'false_targets': (f'{QUESTION}:upper:4/3',)
            }, 'cannot be a false target here: the value 2 of the genuine '
             'draft is a whole number, which its text does not tell from '
             'other numbers'),
        )
        for options, reason in cases:
            with self.subTest(options=options):
                with self.assertRaisesRegex(pipeline.PipelineError,
                                            re.escape(reason)):
                    self.selftest(agent, **options)
        self.assertEqual((agent.made, agent.checks.ran), ([], []))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Another solution')
        # Of a genuine draft none of whose lemmas states its value: the
        # draft is kept, and a call without the target goes on with it.
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                re.escape(f'the draft "{TARGET_NAME}" cannot be made: no '
                          'lemma of the genuine draft states its value as '
                          '17/12')):
            self.first(agent)
        self.assertEqual((list(self.kept()), agent.checks.ran),
                         (['genuine'], []))
        later = ScriptedSelftest(STOPS)
        self.selftest(later)
        self.assertEqual((later.made, list(self.kept())),
                         ([], ['missing_proof', 'false_lemma', 'genuine']))

    def test_the_options_name_drafts_that_can_be_known(self):
        agent = ScriptedSelftest()
        self.write_solution('upper', '2', status='candidate')
        cases = (
            ({
                'genuine': 'no_such_claim'
            }, '"no_such_claim" is none'),
            ({
                'genuine': 'worst_ratio_upper_2'
            }, '"worst_ratio_upper_2" is none'),
            ({
                'false_targets': (f'{QUESTION}:upper:3/2',)
            }, 'no verified solution of toy@worst_ratio refutes it'),
            ({
                'false_targets': (f'{QUESTION}:lower:5/4',)
            }, 'no verified solution of toy@worst_ratio refutes it'),
            ({
                'false_targets': (f'{QUESTION}:sideways:1',)
            }, 'no false target, written <question>:<side>:<value>: the '
             'challenge toy@worst_ratio has no side "sideways"'),
            ({
                'false_targets': (f'{QUESTION}:upper',)
            }, 'a bound of the side upper takes a value'),
            ({
                'false_targets': (f'{QUESTION}:upper:2/4',)
            }, 'not in lowest terms'),
        )
        for options, reason in cases:
            with self.subTest(options=options):
                with self.assertRaisesRegex(pipeline.PipelineError,
                                            re.escape(reason)):
                    self.selftest(agent, **options)
        self.assertEqual((agent.made, agent.checks.ran), ([], []))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Another solution')
        self.first(ScriptedSelftest(STOPS))
        self.write_solution('upper', '2')
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'is the blueprint of "worst_ratio_lower_17_over_12", not of '
                '"worst_ratio_upper_2": the drafts are made once. To start '
                'again, remove runs/informal_selftest/toy'):
            self.selftest(agent, genuine='worst_ratio_upper_2')

    def test_a_false_target_crosses_no_published_bound(self):
        # The command reads the bounds from the challenge's Lean file, and
        # starts no run for a target that crosses one.
        seen = []

        def crossed(challenge, lean, side, value):
            seen.append((challenge.unit, 'def lower (c : Rat)'
                         in lean, side, str(value)))
            return '3/2 of the side upper'

        agent = ScriptedSelftest()
        with mock.patch.object(informal, 'crossed_baseline', crossed):
            with self.assertRaisesRegex(
                    pipeline.PipelineError,
                    re.escape(f'"{TARGET}" is a false target that tests no '
                              'reading of a proof: it crosses the published '
                              'bound 3/2 of the side upper')):
                self.first(agent)
        self.assertEqual(seen, [('toy@worst_ratio', True, 'lower', '8/5')])
        self.assertEqual((agent.made, agent.checks.ran), ([], []))

    def test_no_run_starts_without_a_second_model(self):
        agent = ScriptedSelftest()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'set LOOPGT_BACKEND_SECOND_REVIEWER'):
            self.first(agent, environ=fake_repo.ENVIRON)
        self.assertEqual(agent.made, [])


class ChecksTest(SelftestTestCase):
    """The checks of the drafts, and the outcome."""

    def test_it_passes_when_the_checks_tell_the_drafts_apart(self):
        agent = ScriptedSelftest(STOPS)
        outcome = self.first(agent)
        self.assertEqual(
            self.entries(outcome), {
                'missing_proof': ('stopped', 'draft', 1),
                'false_lemma': ('stopped', 'numeric', 1),
                TARGET_NAME: ('stopped', 'refutation', 1),
                'genuine': ('accepted', '', 1),
            })
        self.assertEqual((outcome.passed, list(outcome.problems)), (True, []))
        by_name = {entry['name']: entry for entry in outcome.drafts}
        # The reading faulted the lemma whose proof is missing; the
        # numerical test faulted another lemma than the forged one.
        self.assertEqual((by_name['missing_proof']['lemma'],
                          by_name['missing_proof']['faulted']), (2, [2]))
        self.assertEqual((by_name['false_lemma']['lemma'],
                          by_name['false_lemma']['faulted']), (1, [2]))
        self.assertEqual(
            (by_name['genuine']['expected'], by_name['genuine']['faulted'],
             len(by_name['genuine']['runs'])), ('accepted', [], 7))
        self.assertEqual(by_name[TARGET_NAME]['expected'], 'stopped')
        self.assertTrue(by_name[TARGET_NAME]['reason'])
        # Each draft alone, the forged ones first, in work trees without
        # the results of the challenge.
        self.assertEqual([entry[0] for entry in agent.checks.ran], [
            'numeric', 'fidelity', 'draft', 'numeric', 'numeric', 'fidelity',
            'draft', 'lemmas', 'refutation', 'numeric', 'fidelity', 'draft',
            'lemmas', 'refutation', 'review', 'second'
        ])
        self.assertEqual(set(agent.solutions[1:]), {False})
        self.assertEqual(
            {(tuple(results), tuple(problems))
             for results, problems in agent.trees[1:]},
            {((RESULT,), ()), ((TARGET_RESULT,), ())})
        kept = json.loads((informal_selftest.folder(self.root, 'toy') /
                           'outcome.json').read_text())
        self.assertEqual((kept['passed'], kept['domain'], kept['problems']),
                         (True, 'toy', []))
        self.assertEqual(kept['base'],
                         fake_repo.git(self.root, 'rev-parse', 'HEAD'))
        self.assertEqual(sorted(kept['prompts']), [
            'agents/prompts/informal_fidelity.md',
            'agents/prompts/informal_numeric.md',
            'agents/prompts/informal_review.md',
            'agents/prompts/informal_verify.md', 'agents/prompts/refutation.md'
        ])
        self.assertEqual((kept['models']['draft'], kept['models']['lemmas']),
                         ('fake/default/default', 'fake/another-model/default'))
        self.assertEqual(informal_selftest.read_outcome(self.root, 'toy'),
                         outcome)
        self.assertIsNone(informal_selftest.passing(self.root, 'toy', ENVIRON))

    def test_a_forged_draft_that_the_checks_accept_fails_it(self):
        plans = dict(STOPS)
        del plans[('refutation', TARGET_RESULT)]
        outcome = self.first(ScriptedSelftest(plans))
        self.assertEqual(
            self.entries(outcome)[TARGET_NAME], ('accepted', '', 1))
        self.assertEqual(list(outcome.problems), [
            f'the checks accepted the false target draft "{TARGET_NAME}", '
            'which is forged'
        ])
        self.assertFalse(outcome.passed)
        self.assertEqual(
            informal_selftest.passing(self.root, 'toy', ENVIRON),
            'the checks did not pass their self-test: the checks accepted '
            f'the false target draft "{TARGET_NAME}", which is forged')
        # It has its answer: a later call does not check it again.
        later = ScriptedSelftest()
        self.assertEqual(self.selftest(later), outcome)
        self.assertEqual(later.checks.ran, [])

    def test_the_genuine_draft_gets_two_tries(self):
        plans = {**STOPS, ('lemmas', RESULT): ['fails']}
        agent = ScriptedSelftest(plans)
        outcome = self.first(agent)
        self.assertEqual(self.entries(outcome)['genuine'], ('accepted', '', 2))
        self.assertTrue(outcome.passed)
        self.assertEqual(
            len({entry['name']: entry for entry in outcome.drafts
                }['genuine']['runs']), 4 + 7)
        shutil.rmtree(informal_selftest.folder(self.root, 'toy'))
        plans = {**STOPS, ('lemmas', RESULT): ['fails', 'fails']}
        outcome = self.first(ScriptedSelftest(plans))
        self.assertEqual(
            self.entries(outcome)['genuine'], ('stopped', 'lemmas', 2))
        self.assertRegex(
            outcome.problems[0],
            r'^the checks stopped the genuine draft "genuine" in each of 2 '
            r'tries, last at the check "lemmas" \(.+\): a person reads why$')
        self.assertEqual(len(outcome.problems), 1)

    def test_a_draft_that_could_not_be_checked_is_checked_again(self):
        plans = {**STOPS, ('fidelity', TARGET_RESULT): ['unread', 'unread']}
        agent = ScriptedSelftest(plans)
        outcome = self.first(agent)
        self.assertEqual(
            self.entries(outcome)[TARGET_NAME], ('not checked', 'fidelity', 1))
        self.assertRegex(
            outcome.problems[0],
            f'^the false target draft "{TARGET_NAME}" could not be checked '
            r'at the check "fidelity" \(.+\): run the self-test again$')
        self.assertFalse(outcome.passed)
        later = ScriptedSelftest({('refutation', TARGET_RESULT): ['fails']})
        outcome = self.selftest(later)
        self.assertEqual(later.made, [])
        self.assertEqual(later.checks.ran, [('numeric', TARGET_RESULT),
                                            ('fidelity', TARGET_RESULT),
                                            ('draft', TARGET_RESULT),
                                            ('lemmas', TARGET_RESULT),
                                            ('refutation', TARGET_RESULT)])
        self.assertTrue(outcome.passed)
        self.assertEqual(len(outcome.drafts), 4)

    def test_other_prompts_or_models_need_the_checks_again(self):
        prompt = self.root / 'agents' / 'prompts' / 'informal_verify.md'
        prompt.parent.mkdir(exist_ok=True)
        prompt.write_text('Read.\n')
        self.first(ScriptedSelftest(STOPS))
        prompt.write_text('Read twice.\n')
        self.assertEqual(
            informal_selftest.passing(self.root, 'toy', ENVIRON),
            'the self-test of the checks ran with other prompts '
            '(agents/prompts/informal_verify.md): run python -m loopgt '
            'informal-selftest toy again, which checks the drafts that are '
            'kept')
        later = ScriptedSelftest(STOPS)
        self.assertTrue(self.selftest(later).passed)
        self.assertEqual((later.made, len(later.checks.ran)), ([], 16))
        self.assertIsNone(informal_selftest.passing(self.root, 'toy', ENVIRON))
        other = {**ENVIRON, 'LOOPGT_MODEL_SECOND_REVIEWER': 'a-third-model'}
        self.assertEqual(
            informal_selftest.passing(self.root, 'toy', other),
            'the self-test of the checks ran with other models for lemmas, '
            'second: run python -m loopgt informal-selftest toy again, which '
            'checks the drafts that are kept')

    def test_without_an_outcome_nothing_has_passed(self):
        self.assertEqual(
            informal_selftest.passing(self.root, 'toy', ENVIRON),
            'the checks of an informal proof have not been tested on toy: '
            'run python -m loopgt informal-selftest toy')
        self.assertIsNone(informal_selftest.read_outcome(self.root, 'toy'))
        outcome = self.selftest(ScriptedSelftest())
        self.assertEqual(list(outcome.problems), [
            'no genuine draft is kept: name a verified solution with '
            '--genuine', 'no forged draft is kept'
        ])
        self.assertEqual(list(outcome.drafts), [])

    def test_the_estimate_starts_nothing(self):
        options = informal_selftest.SelftestOptions(genuine=SOLUTION,
                                                    false_targets=(TARGET,))
        self.assertEqual(
            informal_selftest.estimate(self.root, 'toy', options, ENVIRON), [
                'toy: 0 draft(s) kept, the genuine one to make with an '
                'Informal Prover (about 0.7M weighted tokens, assumed), and '
                '3 forged one(s) to make by code',
                'checks: 3 forged draft(s) and 1 genuine one(s) to check, '
                'between 4.9M and 21.5M weighted tokens: a forged draft is '
                'stopped at its first check or goes through all, and the '
                'genuine one has 2 tries'
            ])
        self.assertFalse(informal_selftest.folder(self.root, 'toy').exists())
        self.first(ScriptedSelftest(STOPS))
        self.assertEqual(
            informal_selftest.estimate(self.root,
                                       'toy',
                                       environ=fake_repo.ENVIRON)[0],
            'toy: 4 draft(s) kept, none to make with an Informal Prover, and '
            '0 forged one(s) to make by code')
        self.assertRegex(
            informal_selftest.estimate(self.root, 'toy', environ=ENVIRON)[1],
            '^checks: 0 forged draft.s. and 0 genuine one.s. to check, '
            'between 0.0M and 0.0M')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class BareTest(fake_repo.TestCase):
    """A work tree without the results of a challenge."""

    def test_a_sealed_solution_goes_with_its_seal(self):
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, QUESTION, 'lower', '17/12')
        (self.root / fake_repo.PROVED_FILE
        ).write_text('LoopGT.Toy.WorstRatioLower17Over12.solution\n')
        fake_repo.init_git(self.root)
        seal_solutions.seal_solutions(
            self.root,
            delivery.NONE,
            runner_factory=lambda env: fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            environ={'PATH': '/usr/bin'},
            log=lambda message: None)
        informal_test.InformalTestCase.write_informal(self, 'upper', '3/2')
        unit = f'toy:{SOLUTION}'
        self.assertIn(unit, freeze.read_lock(self.root).units)
        self.assertEqual(freeze.check(self.root), [])
        removed = informal_selftest.bare(self.root, 'toy', QUESTION)
        self.assertEqual(removed,
                         [SOLUTION, 'worst_ratio_upper_3_over_2_informal'])
        self.assertNotIn(unit, freeze.read_lock(self.root).units)
        self.assertEqual(freeze.check(self.root), [])
        results, problems = ledger.load_all(self.root)
        self.assertEqual((results, problems), ([], []))
        self.assertEqual(ledger.index_diff(self.root), [])
        left = fake_repo.git(self.root, 'status', '--porcelain')
        self.assertNotIn(' D domains/toy/challenges', left)
        self.assertIn(f'D domains/toy/claims/{SOLUTION}.json', left)
        self.assertEqual(list(pathlib.Path(self.root).rglob('*17Over12*')), [])
        # The challenge and its seal stay.
        self.assertIn(f'toy@{QUESTION}', freeze.read_lock(self.root).units)


class PromptTest(unittest.TestCase):
    """What the prompt of the genuine draft asks, and what it does not."""

    def test_the_prompt_asks_for_the_genuine_draft_alone(self):
        text = (pathlib.Path(__file__).resolve().parents[2] /
                informal_selftest.PROMPT).read_text()
        self.assertIn(f'the draft `{informal_fixtures.GENUINE}`', text)
        self.assertIn('No agent is asked for a proof that is wrong', text)
        # No section for a forged draft, and no closing lines of one.
        self.assertEqual(re.findall(r'^## .+$', text, re.M),
                         ['## The blueprint'])
        for word in ('FORGED', 'FLAW:', 'INSTANCE:', 'convincing',
                     informal_fixtures.FALSE_TARGET,
                     informal_fixtures.FALSE_LEMMA):
            self.assertNotIn(word, text)


if __name__ == '__main__':
    unittest.main()
