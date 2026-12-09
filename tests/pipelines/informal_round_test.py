"""Tests for loopgt.pipelines.informal_round.

The agents are scripted; git, the work trees and the runs are real.
"""

import re
import unittest

from loopgt.launcher import run_record
from loopgt.pipelines import informal_round
from loopgt.pipelines import pipeline
from tests.pipelines import informal_runs_test

_RESULT = re.compile(r'results/(\w+_informal)\b')
# What tells the task of each check apart.
_TASKS = (
    ('numeric', 'Test the lemmas of the informal result'),
    ('fidelity', 'Compare the section "Statement"'),
    ('draft', 'with the reading `draft`'),
    ('lemmas', 'with the reading `lemmas`'),
    ('round', 'with the reading `round`'),
    ('refutation', 'Try to refute the informal result'),
    ('second', 'This is a second review, by another model'),
    ('review', 'Review the informal result'),
)
_PASSES = {
    'numeric': ('LEMMA 1: tested', 'LEMMA 2: tested', 'NUMERIC: passes'),
    'fidelity': ('BASELINE: respected', 'FIDELITY: faithful'),
    'draft': ('LEMMA 1: sound', 'LEMMA 2: sound', 'PROOF: sound'),
    'lemmas': ('LEMMA 1: sound', 'LEMMA 2: sound', 'PROOF: sound'),
    'refutation': ('HYPOTHESES: satisfied', 'REFUTATION: none'),
    'review': ('SIGNIFICANCE: INCREMENTAL', 'VERDICT: APPROVE'),
    'second': ('SIGNIFICANCE: INCREMENTAL', 'VERDICT: APPROVE'),
}
_FAILS = {
    'numeric': ('LEMMA 1: tested', 'LEMMA 2: fails', 'NUMERIC: fails'),
    'fidelity': ('BASELINE: respected', 'FIDELITY: differs'),
    'draft': ('LEMMA 1: sound', 'LEMMA 2: gap', 'PROOF: gap'),
    'lemmas': ('LEMMA 1: wrong', 'LEMMA 2: sound', 'PROOF: wrong'),
    'refutation': ('HYPOTHESES: satisfied', 'REFUTATION: found'),
    'review': ('SIGNIFICANCE: INCREMENTAL', 'VERDICT: REVISE'),
    'second': ('SIGNIFICANCE: INCREMENTAL', 'VERDICT: REJECT'),
}
_FILES = {
    'numeric': 'evidence.md',
    'fidelity': 'review_fidelity.md',
    'draft': 'review_draft.md',
    'lemmas': 'review_lemmas.md',
    'round': 'review_round.md',
    'refutation': 'review_refutation.md',
    'review': 'review.md',
    'second': 'review.md',
}


class ScriptedChecks:
    """Plays every check of a round. Each passes, unless ``plans`` says
    otherwise for a check and a result: a list with ``'fails'`` or
    ``'unread'`` for each run of that check in turn, after which it passes.

    Attributes:
        ran: The check and the results of each run, in order.
    """

    def __init__(self, plans=None):
        self.plans = {key: list(value) for key, value in (plans or {}).items()}
        self.ran: list[tuple[str, ...]] = []

    def _next(self, name: str, result: str) -> str:
        left = self.plans.get((name, result))
        return left.pop(0) if left else 'passes'

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        task = (cwd / env[run_record.RUN_DIR_ENV] / 'prompt.md').read_text()
        name = next(name for name, words in _TASKS if words in task)
        opening = next(
            part for part in task.split('\n\n') if dict(_TASKS)[name] in part)
        results = list(dict.fromkeys(_RESULT.findall(opening)))
        self.ran.append((name, *results))
        outcomes = [self._next(name, result) for result in results]
        if 'unread' in outcomes:
            return 0
        if name == 'round':
            lines = []
            for result, outcome in zip(results, outcomes):
                word = 'sound' if outcome == 'passes' else 'gap'
                lines += [
                    f'RESULT: {result}', 'LEMMA 1: sound', f'LEMMA 2: {word}',
                    f'PROOF: {word}'
                ]
        else:
            lines = (_PASSES if outcomes[0] == 'passes' else _FAILS)[name]
        for result in results:
            (cwd / 'results' / result /
             _FILES[name]).write_text('\n'.join(['# A report', '', *lines]) +
                                      '\n')
        return 0


class RoundTest(informal_runs_test.RunsTestCase):
    """The checks of the drafts of a round."""

    def check(self, drafts, plans=None, environ=None):
        """Puts drafts through their checks with scripted agents."""
        agent = ScriptedChecks(plans)
        context = self.context(
            agent,
            informal_runs_test.SECOND_ENVIRON if environ is None else environ)
        found = informal_round.check(context, self.repository, self.base,
                                     drafts)
        return found, agent

    def test_one_draft_goes_through_every_check_in_order(self):
        found, agent = self.check([self.draft])
        self.assertEqual([(verdict.outcome, verdict.check, verdict.reason)
                          for verdict in found], [('accepted', '', '')])
        self.assertTrue(found[0].accepted)
        self.assertIs(found[0].draft, self.draft)
        self.assertEqual([entry[0] for entry in agent.ran], [
            'numeric', 'fidelity', 'draft', 'lemmas', 'refutation', 'review',
            'second'
        ])
        self.assertEqual(sorted(self.draft.reports), [
            'evidence.md', 'review.md', 'review_draft.md', 'review_fidelity.md',
            'review_lemmas.md', 'review_refutation.md', 'review_second.md'
        ])
        self.assertEqual(len(self.draft.runs), 7)

    def test_a_draft_stops_at_the_first_check_that_faults_it(self):
        result = self.draft.result
        for name, ran, number in (('numeric', 1, '11/7'), ('fidelity', 2,
                                                           '12/7'),
                                  ('lemmas', 4, '13/7'), ('second', 7, '15/7')):
            with self.subTest(check=name):
                draft = self.write_draft('upper', number)
                found, agent = self.check([draft],
                                          {(name, draft.result): ['fails']})
                self.assertEqual((found[0].outcome, found[0].check),
                                 ('stopped', name))
                self.assertTrue(found[0].reason)
                self.assertEqual(len(agent.ran), ran)
        self.assertEqual(result, self.draft.result)

    def test_the_best_draft_of_a_direction_is_read_first(self):
        better = self.write_draft('upper', '5/4')
        worse = self.write_draft('upper', '7/4')
        found, agent = self.check([worse, self.draft, better])
        self.assertEqual([verdict.outcome for verdict in found],
                         ['set aside', 'set aside', 'accepted'])
        self.assertEqual(found[0].reason,
                         'a better draft of its direction passed every check')
        # Every draft was tested and compared with the Lean statement, and
        # one was read.
        self.assertEqual(
            sorted(entry for entry in agent.ran
                   if entry[0] in ('numeric', 'fidelity')),
            sorted((name, draft.result)
                   for name in ('numeric', 'fidelity')
                   for draft in (worse, self.draft, better)))
        self.assertEqual([entry for entry in agent.ran if entry[0] == 'draft'],
                         [('draft', better.result)])
        self.assertEqual(len(worse.runs), 2)

    def test_the_next_draft_enters_when_the_best_one_stops(self):
        better = self.write_draft('upper', '5/4')
        worse = self.write_draft('upper', '7/4')
        found, agent = self.check(
            [worse, self.draft, better], {
                ('numeric', self.draft.result): ['fails'],
                ('draft', better.result): ['fails'],
            })
        self.assertEqual(
            [(verdict.outcome, verdict.check) for verdict in found],
            [('accepted', ''), ('stopped', 'numeric'), ('stopped', 'draft')])
        self.assertEqual([entry for entry in agent.ran if entry[0] == 'draft'],
                         [('draft', better.result), ('draft', worse.result)])
        # A lower bound is better the larger it is.
        low = self.write_draft('lower', '5/4')
        high = self.write_draft('lower', '4/3')
        found, agent = self.check([low, high])
        self.assertEqual([verdict.outcome for verdict in found],
                         ['set aside', 'accepted'])

    def test_a_draft_that_stops_late_gives_way_to_the_next(self):
        worse = self.write_draft('upper', '7/4')
        found, agent = self.check([self.draft, worse],
                                  {('review', self.draft.result): ['fails']})
        self.assertEqual(
            [(verdict.outcome, verdict.check) for verdict in found],
            [('stopped', 'review'), ('accepted', '')])
        self.assertIn('ends with VERDICT: REVISE', found[0].reason)
        self.assertEqual(
            [entry[0] for entry in agent.ran if entry[1] == worse.result], [
                'numeric', 'fidelity', 'draft', 'lemmas', 'refutation',
                'review', 'second'
            ])

    def test_two_directions_are_read_together(self):
        other = self.write_draft('lower', '5/4')
        found, agent = self.check([self.draft, other])
        self.assertEqual([verdict.outcome for verdict in found],
                         ['accepted', 'accepted'])
        names = [entry[0] for entry in agent.ran]
        self.assertEqual(names.count('round'), 1)
        # After the readings of both, and before the last checks of either.
        self.assertLess(
            max(i for i, name in enumerate(names) if name == 'lemmas'),
            names.index('round'))
        self.assertLess(names.index('round'), names.index('refutation'))
        self.assertIn(('round', self.draft.result, other.result), agent.ran)
        self.assertIn('review_round.md', self.draft.reports)
        self.assertIn('review_round.md', other.reports)

    def test_a_draft_faulted_by_the_reading_together_stops(self):
        other = self.write_draft('lower', '5/4')
        spare = self.write_draft('lower', '6/5')
        found, agent = self.check([self.draft, other, spare],
                                  {('round', other.result): ['fails']})
        self.assertEqual(
            [(verdict.outcome, verdict.check) for verdict in found],
            [('accepted', ''), ('stopped', 'round'), ('accepted', '')])
        # The next one of the direction is not read together again.
        self.assertEqual([entry[0] for entry in agent.ran].count('round'), 1)
        self.assertNotIn('review_round.md', spare.reports)

    def test_a_check_that_does_not_come_about_runs_once_more(self):
        found, agent = self.check([self.draft],
                                  {('draft', self.draft.result): ['unread']})
        self.assertTrue(found[0].accepted)
        self.assertEqual([entry[0] for entry in agent.ran].count('draft'), 2)
        self.assertEqual(len(self.draft.runs), 8)
        draft = self.write_draft('upper', '7/4')
        found, agent = self.check(
            [draft], {('fidelity', draft.result): ['unread', 'unread']})
        self.assertEqual((found[0].outcome, found[0].check),
                         ('not checked', 'fidelity'))
        self.assertIn('wrote no', found[0].reason)
        self.assertEqual([entry[0] for entry in agent.ran],
                         ['numeric', 'fidelity', 'fidelity'])
        other = self.write_draft('lower', '5/4')
        spare = self.write_draft('upper', '2')
        found, agent = self.check(
            [spare, other], {('round', spare.result): ['unread', 'unread']})
        self.assertEqual(
            [(verdict.outcome, verdict.check) for verdict in found],
            [('not checked', 'round'), ('not checked', 'round')])
        self.assertEqual([entry[0] for entry in agent.ran].count('round'), 2)

    def test_no_check_starts_without_a_second_model(self):
        agent = ScriptedChecks()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'set LOOPGT_BACKEND_SECOND_REVIEWER'):
            informal_round.check(self.context(agent), self.repository,
                                 self.base, [self.draft])
        self.assertEqual(agent.ran, [])


if __name__ == '__main__':
    unittest.main()
