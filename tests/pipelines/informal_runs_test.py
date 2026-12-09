"""Tests for loopgt.pipelines.informal_runs.

The agents are scripted; git, the work trees and the runs are real.
"""

import json
import shutil
import unittest

from loopgt.core import freeze
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_checks
from loopgt.pipelines import informal_runs
from loopgt.pipelines import pipeline
from loopgt.records import informal
from loopgt.records import scaffold
from tests import fake_repo
from tests.records import informal_test

QUESTION = informal_test.QUESTION
SECOND_ENVIRON = {
    **fake_repo.ENVIRON,
    'LOOPGT_BACKEND_SECOND_REVIEWER': 'fake',
    'LOOPGT_MODEL_SECOND_REVIEWER': 'another-model',
}


class ScriptedCheck:
    """Plays the run of a check: it writes files into its work tree.

    Attributes:
        writes: What it writes, by path from the root.
        code: Its exit code.
        commits: Whether it commits what it wrote.
        tasks: The task of each run.
        seen: The files of ``results/`` that each run found, with the text
            of each ``proof.md``.
        environs: The ``LOOPGT_*`` settings of each run.
    """

    def __init__(self, writes, code=0, commits=False):
        self.writes = dict(writes)
        self.code = code
        self.commits = commits
        self.tasks: list[str] = []
        self.seen: list[dict[str, str]] = []
        self.environs: list[dict[str, str]] = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.tasks.append(
            (cwd / env[run_record.RUN_DIR_ENV] / 'prompt.md').read_text())
        self.environs.append({
            key: value
            for key, value in env.items()
            if key.startswith('LOOPGT_')
        })
        self.seen.append({
            path.relative_to(cwd).as_posix():
                (path.read_text() if path.name == 'proof.md' else '')
            for path in sorted((cwd / 'results').rglob('*'))
            if path.is_file()
        })
        for name, text in self.writes.items():
            (cwd / name).parent.mkdir(parents=True, exist_ok=True)
            (cwd / name).write_text(text)
        if self.commits:
            fake_repo.git(cwd, 'add', '-A')
            fake_repo.git(cwd, 'commit', '-q', '-m', 'A report')
        return self.code


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RunsTestCase(fake_repo.TestCase):
    """A draft of an informal result on a branch of its own."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.write_solvable(self.root)
        fake_repo.init_git(self.root)
        self.repository = delivery.Repository(self.root, fake_repo.git_runner)
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.logged: list[str] = []
        self.draft = self.write_draft('upper', '3/2')

    def write_draft(self, side: str, number: str) -> informal_runs.Draft:
        """Writes a draft on a branch of its own, and returns it as its
        commit holds it; HEAD goes back to the base."""
        fake_repo.git(self.root, 'checkout', '-q', '-b',
                      f'draft-{side}-{number.replace("/", "-")}', self.base)
        written = scaffold.new_informal(self.root, QUESTION, side, number)
        result = written[0].parent.name
        written[-1].write_text(
            informal_test.blueprint(
                informal.expression('toy', QUESTION, side,
                                    informal_test.value(number))))
        (written[0].parent / 'sources.json').write_text('{"sources": []}\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', f'Prove {side}')
        commit = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        fake_repo.git(self.root, 'checkout', '-q', 'main')
        return informal_runs.load(self.repository, commit, result)

    def context(self, agent, environ=None) -> pipeline.Context:
        """Returns a context whose runs a scripted agent plays."""
        return pipeline.make_context(
            self.root,
            None,
            False,
            environ=fake_repo.ENVIRON if environ is None else environ,
            executor=fake_repo.reporting(agent),
            log=self.logged.append)

    def report(self, name: str, *closing: str) -> dict[str, str]:
        """What a scripted run writes: the report of a check, which ends
        with some lines."""
        check = informal_checks.by_name(name)
        return {
            f'results/{self.draft.result}/{check.writes}':
                '\n'.join(['# A report', '', *closing]) + '\n'
        }

    def run_check(self, name: str, agent, environ=None):
        """Runs one check of the draft with a scripted agent."""
        return informal_runs.run(self.context(agent, environ), self.repository,
                                 self.draft, informal_checks.by_name(name))


class RunTest(RunsTestCase):
    """One check of one draft."""

    def test_a_draft_is_read_from_its_commit(self):
        self.assertEqual(
            (self.draft.result, self.draft.domain, self.draft.question,
             self.draft.side, self.draft.value, self.draft.lemmas),
            ('worst_ratio_upper_3_over_2_informal', 'toy', QUESTION, 'upper',
             informal_test.value('3/2'), 2))
        self.assertEqual(
            (self.draft.reports, self.draft.findings, self.draft.runs),
            ({}, [], []))
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'holds no informal result "none"'):
            informal_runs.load(self.repository, self.draft.commit, 'none')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'holds no informal result'):
            informal_runs.load(self.repository, self.base, self.draft.result)

    def test_a_report_that_passes_is_kept_with_the_draft(self):
        agent = ScriptedCheck(
            self.report('numeric', 'LEMMA 1: tested', 'LEMMA 2: tested',
                        'NUMERIC: passes'))
        found = self.run_check('numeric', agent)
        self.assertTrue(found.passed)
        self.assertEqual(self.draft.findings, [found])
        self.assertEqual(list(self.draft.reports), ['evidence.md'])
        self.assertIn('NUMERIC: passes', self.draft.reports['evidence.md'])
        # The run is recorded in the repository, and nothing else is there.
        self.assertEqual(len(self.draft.runs), 1)
        self.assertTrue(
            (self.root / 'runs' / self.draft.runs[0] / 'run.json').is_file())
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        self.assertEqual(
            fake_repo.git(self.root, 'worktree', 'list').count('\n'), 0)
        self.assertIn('agents/prompts/informal_numeric.md', agent.tasks[0])
        self.assertIn(f'{self.draft.result}: numeric: passed', self.logged)

    def test_a_report_that_fails_is_kept_too(self):
        found = self.run_check(
            'draft',
            ScriptedCheck(
                self.report('draft', 'LEMMA 1: sound', 'LEMMA 2: gap',
                            'PROOF: gap')))
        self.assertEqual((found.outcome, found.lemmas), ('failed', (2,)))
        self.assertEqual(list(self.draft.reports), ['review_draft.md'])
        self.assertIn(
            f'{self.draft.result}: draft: failed (the reading `draft` grades '
            'the proof gap: Lemma 2 (gap))', self.logged)

    def test_a_check_sees_only_what_it_may(self):
        folder = f'results/{self.draft.result}'
        whole = sorted(f'{folder}/{name}' for name in ('claim.md', 'proof.md',
                                                       'result.json',
                                                       'sources.json'))
        agent = ScriptedCheck(
            self.report('numeric', 'LEMMA 1: tested', 'LEMMA 2: tested',
                        'NUMERIC: passes'))
        self.run_check('numeric', agent)
        self.assertEqual(sorted(agent.seen[0]), whole)
        self.assertIn('## Lemma 1.', agent.seen[0][f'{folder}/proof.md'])
        # A reading of the proof does not see the evidence.
        agent = ScriptedCheck(
            self.report('draft', 'LEMMA 1: sound', 'LEMMA 2: sound',
                        'PROOF: sound'))
        self.run_check('draft', agent)
        self.assertEqual(sorted(agent.seen[0]), whole)
        # A check of the statement sees the proof up to its lemmas.
        agent = ScriptedCheck(
            self.report('fidelity', 'BASELINE: respected',
                        'FIDELITY: faithful'))
        self.assertTrue(self.run_check('fidelity', agent).passed)
        self.assertEqual(sorted(agent.seen[0]), [
            f'{folder}/claim.md', f'{folder}/proof.md', f'{folder}/result.json'
        ])
        self.assertIn('## Statement', agent.seen[0][f'{folder}/proof.md'])
        self.assertNotIn('Lemma', agent.seen[0][f'{folder}/proof.md'])
        # The review of record sees the proof and every report so far.
        agent = ScriptedCheck(
            self.report('review', 'SIGNIFICANCE: INCREMENTAL',
                        'VERDICT: APPROVE'))
        self.assertTrue(self.run_check('review', agent).passed)
        self.assertEqual(
            sorted(agent.seen[0]),
            sorted(whole + [
                f'{folder}/evidence.md', f'{folder}/review_draft.md',
                f'{folder}/review_fidelity.md'
            ]))
        self.assertIn('## Lemma 2.', agent.seen[0][f'{folder}/proof.md'])
        self.assertEqual(sorted(self.draft.reports), [
            'evidence.md', 'review.md', 'review_draft.md', 'review_fidelity.md'
        ])

    def test_the_refuter_works_without_the_challenge(self):
        seen = {}

        class Refuter(ScriptedCheck):
            """Looks for the challenge's files before it reports."""

            def __call__(self, argv, cwd, env, stdin):
                seen['challenge'] = sorted(
                    path.relative_to(cwd).as_posix()
                    for path in cwd.rglob('*')
                    if path.is_file() and 'runs' not in path.parts and
                    '.git' not in path.parts and
                    ('worst_ratio' in path.name or 'WorstRatio' in
                     path.as_posix()) and 'results' not in path.parts)
                seen['intact'] = freeze.check(cwd)
                return super().__call__(argv, cwd, env, stdin)

        agent = Refuter(
            self.report('refutation', 'HYPOTHESES: satisfied',
                        'REFUTATION: none'))
        found = self.run_check('refutation', agent)
        self.assertTrue(found.passed, found.reason)
        self.assertEqual(seen, {'challenge': [], 'intact': []})
        self.assertNotIn('Lemma',
                         agent.seen[0][f'results/{self.draft.result}/proof.md'])
        self.assertIn('does not hold the challenge\'s files', agent.tasks[0])
        # The repository's own lock and files are as they were.
        self.assertEqual(freeze.check(self.root), [])
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_what_the_numerical_test_and_a_review_may_add(self):
        folder = f'results/{self.draft.result}'
        writes = self.report('numeric', 'LEMMA 1: tested', 'LEMMA 2: tested',
                             'NUMERIC: passes')
        writes[f'{folder}/certificate_lemma_2.json'] = '{"type": "toy"}\n'
        agent = ScriptedCheck(writes)
        self.assertTrue(self.run_check('numeric', agent).passed)
        self.assertEqual(sorted(self.draft.reports),
                         ['certificate_lemma_2.json', 'evidence.md'])
        writes = self.report('review', 'SIGNIFICANCE: INCREMENTAL',
                             'VERDICT: APPROVE')
        writes[f'{folder}/review_literature.md'] = 'Searched.\n'
        agent = ScriptedCheck(writes)
        self.assertTrue(self.run_check('review', agent).passed)
        self.assertEqual(self.draft.reports['review_literature.md'],
                         'Searched.\n')
        # The blind review is written as a review and kept under its name,
        # without the first review in its work tree.
        writes = self.report('second', 'SIGNIFICANCE: INCREMENTAL',
                             'VERDICT: REVISE')
        writes[f'{folder}/review_literature.md'] = 'Searched again.\n'
        agent = ScriptedCheck(writes)
        found = self.run_check('second', agent, SECOND_ENVIRON)
        self.assertEqual(found.outcome, 'failed')
        self.assertNotIn(f'{folder}/review.md', agent.seen[0])
        self.assertNotIn(f'{folder}/review_literature.md', agent.seen[0])
        self.assertIn(f'{folder}/evidence.md', agent.seen[0])
        self.assertIn('VERDICT: REVISE', self.draft.reports['review_second.md'])
        self.assertIn('VERDICT: APPROVE', self.draft.reports['review.md'])
        self.assertEqual(self.draft.reports['review_literature.md'],
                         'Searched.\n')

    def test_a_check_that_does_not_come_about_is_not_read(self):
        folder = f'results/{self.draft.result}'
        passes = self.report('draft', 'LEMMA 1: sound', 'LEMMA 2: sound',
                             'PROOF: sound')
        cases = (
            (ScriptedCheck({}), f'wrote no {folder}/review_draft.md'),
            (ScriptedCheck(passes, code=1), 'ended with status "failed"'),
            (ScriptedCheck(passes, commits=True), 'committed in its work tree'),
            (ScriptedCheck({
                **passes, f'{folder}/proof.md': 'Another proof.\n'
            }), f'changed files that are not its report: {folder}/proof.md'),
            (ScriptedCheck({
                **passes, 'notes.md': 'A note.\n'
            }), 'changed files that are not its report: notes.md'),
            (ScriptedCheck({
                **passes, f'{folder}/review_lemmas.md': 'Another report.\n'
            }), f'not its report: {folder}/review_lemmas.md'),
            (ScriptedCheck({
                **passes, f'{folder}/certificate.json': '{}\n'
            }), f'not its report: {folder}/certificate.json'),
            (ScriptedCheck(self.report('draft', 'PROOF: sound')),
             'review_draft.md does not end with'),
        )
        for agent, expected in cases:
            with self.subTest(expected=expected):
                found = self.run_check('draft', agent)
                self.assertEqual(found.outcome, 'unread')
                self.assertIn(expected, found.reason)
                self.assertEqual(self.draft.reports, {})
        # Every run that started is on record, and each check is a finding.
        self.assertEqual(len(self.draft.runs), len(cases))
        self.assertEqual(len(self.draft.findings), len(cases))
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_a_run_that_does_not_start_is_not_read(self):

        def missing(argv, cwd, env, stdin):
            raise run_record.AgentNotFoundError('the agent is not installed')

        found = self.run_check('draft', missing)
        self.assertEqual(found.outcome, 'unread')
        self.assertEqual(
            found.reason, 'the run of the check "draft" did not start: the '
            'agent is not installed')
        self.assertEqual((self.draft.reports, self.draft.runs), ({}, []))
        self.assertEqual(
            fake_repo.git(self.root, 'worktree', 'list').count('\n'), 0)

    def test_the_second_reading_runs_on_another_model(self):
        passes = self.report('lemmas', 'LEMMA 1: sound', 'LEMMA 2: sound',
                             'PROOF: sound')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'set LOOPGT_BACKEND_SECOND_REVIEWER'):
            self.run_check('lemmas', ScriptedCheck(passes))
        same = {**fake_repo.ENVIRON, 'LOOPGT_BACKEND_SECOND_REVIEWER': 'fake'}
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'as the first: set'):
            self.run_check('lemmas', ScriptedCheck(passes), same)
        self.assertEqual(self.draft.runs, [])
        agent = ScriptedCheck(passes)
        self.assertTrue(self.run_check('lemmas', agent, SECOND_ENVIRON).passed)
        self.assertEqual(agent.environs[0].get('LOOPGT_MODEL_REVIEWER'),
                         'another-model')
        record = json.loads(
            (self.root / 'runs' / self.draft.runs[0] / 'run.json').read_text())
        self.assertEqual(record['role'], 'reviewer')
        # The first reading runs on the Reviewer's own settings.
        agent = ScriptedCheck(
            self.report('draft', 'LEMMA 1: sound', 'LEMMA 2: sound',
                        'PROOF: sound'))
        self.assertTrue(self.run_check('draft', agent, SECOND_ENVIRON).passed)
        self.assertNotIn('LOOPGT_MODEL_REVIEWER', agent.environs[0])


class RoundTest(RunsTestCase):
    """The drafts of a round, read together."""

    def setUp(self):
        super().setUp()
        self.other = self.write_draft('lower', '5/4')

    def read_together(self, writes, **more):
        """Runs the check of the round with a scripted agent."""
        agent = ScriptedCheck(writes, **more)
        found = informal_runs.run_round(self.context(agent), self.repository,
                                        self.base, [self.draft, self.other])
        return found, agent

    def closing(self, first: str = 'sound', second: str = 'sound') -> str:
        """A report on the two drafts, with the grade of each."""
        return '\n'.join([
            '# A report', '', f'RESULT: {self.draft.result}', 'LEMMA 1: sound',
            f'LEMMA 2: {first}', f'PROOF: {first}',
            f'RESULT: {self.other.result}', 'LEMMA 1: sound',
            f'LEMMA 2: {second}', f'PROOF: {second}'
        ]) + '\n'

    def test_each_draft_gets_its_finding_and_the_report(self):
        report = self.closing(second='gap')
        found, agent = self.read_together({
            f'results/{self.draft.result}/review_round.md': report,
            f'results/{self.other.result}/review_round.md': report,
        })
        self.assertTrue(found[self.draft.result].passed)
        self.assertEqual(found[self.other.result].outcome, 'failed')
        for draft in (self.draft, self.other):
            self.assertEqual(draft.reports, {'review_round.md': report})
            self.assertEqual(draft.findings, [found[draft.result]])
            self.assertEqual(len(draft.runs), 1)
        self.assertEqual(self.draft.runs, self.other.runs)
        # Its work tree held both proofs, on the base.
        proofs = sorted(
            name for name in agent.seen[0] if name.endswith('/proof.md'))
        self.assertEqual(proofs, [
            f'results/{self.other.result}/proof.md',
            f'results/{self.draft.result}/proof.md'
        ])
        self.assertIn('with the reading `round`', agent.tasks[0])
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_a_report_that_cannot_be_read_counts_for_no_draft(self):
        found, _ = self.read_together(
            {f'results/{self.draft.result}/review_round.md': 'No lines.\n'})
        self.assertEqual({finding.outcome for finding in found.values()},
                         {'unread'})
        found, _ = self.read_together({})
        self.assertIn(f'wrote no results/{self.draft.result}/review_round.md',
                      found[self.other.result].reason)
        found, _ = self.read_together({
            f'results/{self.draft.result}/review_round.md': self.closing(),
            f'results/{self.other.result}/proof.md': 'Changed.\n'
        })
        self.assertIn('changed files that are not its report',
                      found[self.draft.result].reason)
        for draft in (self.draft, self.other):
            self.assertEqual(draft.reports, {})
            self.assertEqual(len(draft.findings), 3)


if __name__ == '__main__':
    unittest.main()
