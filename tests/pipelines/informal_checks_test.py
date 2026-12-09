"""Tests for loopgt.pipelines.informal_checks."""

import pathlib
import unittest

from loopgt.pipelines import informal_checks
from loopgt.records import informal

_ROOT = pathlib.Path(__file__).resolve().parents[2]
_RESULT = 'worst_ratio_upper_3_over_2_informal'


def _check(name: str) -> informal_checks.Check:
    return informal_checks.by_name(name)


def _report(*closing: str) -> str:
    """A report that ends with some lines."""
    return '\n'.join(['# A report', '', '## Lemmas', '', 'Read.', '', *closing
                     ]) + '\n\n'


class ChecksTest(unittest.TestCase):
    """The checks, their prompts and their tasks."""

    def test_every_check_has_its_prompt_and_its_role(self):
        for check in informal_checks.CHECKS:
            with self.subTest(check=check.name):
                self.assertTrue((_ROOT / check.prompt).is_file())
                self.assertTrue(
                    (_ROOT / 'agents/roles' / f'{check.role}.md').is_file())
        self.assertTrue((_ROOT / informal_checks.PROOF_PROMPT).is_file())
        self.assertEqual([check.name for check in informal_checks.CHECKS], [
            'numeric', 'fidelity', 'draft', 'lemmas', 'round', 'refutation',
            'review', 'second'
        ])
        # Two readings of one proof, and the two reviews, differ in model.
        self.assertEqual([
            check.name for check in informal_checks.CHECKS if check.second_model
        ], ['lemmas', 'second'])

    def test_a_prompt_names_the_report_and_the_lines_that_are_read(self):
        wanted = {
            'numeric':
                ('evidence.md', 'LEMMA 1: tested', 'LEMMA 2: nothing to test',
                 'LEMMA 3: fails', 'NUMERIC: fails', '`NUMERIC: passes`'),
            'fidelity': ('review_fidelity.md', 'BASELINE: respected',
                         'FIDELITY: faithful', '`BASELINE: crossed`',
                         '`FIDELITY: differs`'),
            'draft': ('review_draft.md', 'LEMMA 1: sound', 'LEMMA 2: gap',
                      'PROOF: gap', '`PROOF: wrong`', '`PROOF: sound`'),
            'lemmas': ('review_lemmas.md', 'Reading `lemmas`'),
            'round': ('review_round.md', 'RESULT: <id>', 'Reading `round`'),
            'refutation': ('review_refutation.md', 'HYPOTHESES: satisfied',
                           'REFUTATION: none'),
            'review': ('review.md', 'SIGNIFICANCE: SUBSTANTIVE | INCREMENTAL '
                       '| KNOWN', 'VERDICT: APPROVE | REVISE | REJECT'),
        }
        for name, words in wanted.items():
            text = (_ROOT / _check(name).prompt).read_text()
            for word in words:
                with self.subTest(check=name, word=word):
                    self.assertIn(word, text)
        # The prover's prompt gives the form that the ledger checks.
        prover = (_ROOT / informal_checks.PROOF_PROMPT).read_text()
        for word in (f'## {informal.STATEMENT_HEADING}', *informal.LEMMA_PARTS,
                     'new-informal', 'ATTEMPT: proved <value> | failed'):
            self.assertIn(word, prover)

    def test_a_task_names_the_prompt_the_reading_and_the_report(self):
        for check in informal_checks.CHECKS:
            text = informal_checks.task(check, _RESULT)
            with self.subTest(check=check.name):
                self.assertIn(check.prompt, text)
                self.assertIn(f'results/{_RESULT}', text)
                self.assertIn('Commit nothing', text)
        self.assertIn('with the reading `draft`',
                      informal_checks.task(_check('draft'), _RESULT))
        self.assertIn('with the reading `lemmas`',
                      informal_checks.task(_check('lemmas'), _RESULT))
        together = informal_checks.task(_check('round'), _RESULT, ['other'])
        self.assertIn(
            f'with the reading `round`: results/{_RESULT}, results/other.',
            together)
        self.assertIn(
            f'Write nothing but results/{_RESULT}/review_round.md, '
            'results/other/review_round.md,', together)
        self.assertIn(
            f'Write nothing but results/{_RESULT}/evidence.md, and '
            f'certificates in results/{_RESULT} if you make any,',
            informal_checks.task(_check('numeric'), _RESULT))
        self.assertIn(f'the review files of results/{_RESULT}',
                      informal_checks.task(_check('review'), _RESULT))
        for name in ('fidelity', 'refutation'):
            self.assertIn('up to its first lemma, and nothing of the proof',
                          informal_checks.task(_check(name), _RESULT))
        self.assertIn('a second review, by another model',
                      informal_checks.task(_check('second'), _RESULT))
        self.assertNotIn('second review',
                         informal_checks.task(_check('review'), _RESULT))

    def test_a_check_sees_what_its_work_is_about(self):
        names = [
            'result.json', 'claim.md', 'proof.md', 'sources.json',
            'certificate.json', 'evidence.md', 'review_fidelity.md',
            'review_draft.md', 'review_lemmas.md', 'review_round.md',
            'review_refutation.md', 'review.md', 'review_literature.md',
            'review_second.md', 'summary.md', 'runs.json', 'runs/r1/run.json'
        ]
        first = ['result.json', 'claim.md', 'proof.md']
        proof = first + ['sources.json', 'certificate.json']
        reports = proof + [
            'evidence.md', 'review_fidelity.md', 'review_draft.md',
            'review_lemmas.md', 'review_round.md', 'review_refutation.md'
        ]
        wanted = {
            'numeric': proof,
            'fidelity': first,
            'draft': proof,
            'lemmas': proof,
            'round': proof,
            'refutation': first,
            'review': reports,
            'second': reports,
        }
        for name, seen in wanted.items():
            with self.subTest(check=name):
                self.assertEqual(informal_checks.visible(_check(name), names),
                                 seen)
        text = ('# A proof\n\n## Statement\n\n`p`\n\nIn English.\n\n'
                '## Lemma 1. A step\n\n**Statement.** S.\n')
        cut = '# A proof\n\n## Statement\n\n`p`\n\nIn English.\n\n'
        for name in ('fidelity', 'refutation'):
            self.assertEqual(
                informal_checks.material(_check(name), 'proof.md', text), cut)
            self.assertEqual(
                informal_checks.material(_check(name), 'claim.md', text), text)
        self.assertEqual(
            informal_checks.material(_check('draft'), 'proof.md', text), text)
        self.assertEqual(informal.lemma_count(text), 1)
        self.assertEqual(informal.lemma_count(cut), 0)
        self.assertEqual(informal.statement_part(cut), cut)


class ReadTest(unittest.TestCase):
    """What the closing lines of a report say."""

    def _read(self, name: str, *closing: str, lemmas: int = 2):
        return informal_checks.read(_check(name), _report(*closing), lemmas)

    def test_the_numerical_test(self):
        found = self._read('numeric', 'LEMMA 1: tested',
                           'LEMMA 2: nothing to test', 'NUMERIC: passes')
        self.assertTrue(found.passed)
        self.assertEqual((found.check, found.reason, found.lemmas),
                         ('numeric', '', ()))
        found = self._read('numeric', 'LEMMA 1: tested', 'LEMMA 2: fails',
                           'NUMERIC: fails')
        self.assertEqual(
            (found.outcome, found.reason, found.lemmas, found.wrong),
            ('failed', 'a computation fails: Lemma 2', (2,), True))
        # The statement against the calibration, with every lemma tested.
        found = self._read('numeric', 'LEMMA 1: tested', 'LEMMA 2: tested',
                           'NUMERIC: fails')
        self.assertEqual(
            (found.outcome, found.reason),
            ('failed',
             'a computation fails: the section "Statement" against the '
             'calibration'))
        # A lemma that fails beside a line that passes is no pass.
        found = self._read('numeric', 'LEMMA 1: fails', 'LEMMA 2: tested',
                           'NUMERIC: passes')
        self.assertEqual((found.outcome, found.lemmas), ('failed', (1,)))

    def test_a_report_that_does_not_end_as_asked_is_not_read(self):
        for name, closing in (
            ('numeric', ('LEMMA 1: tested', 'NUMERIC: passes')),
            ('numeric', ('LEMMA 1: tested', 'LEMMA 3: tested',
                         'NUMERIC: passes')),
            ('numeric', ('LEMMA 1: tested', 'LEMMA 2: fine',
                         'NUMERIC: passes')),
            ('numeric', ('LEMMA 1: tested', 'LEMMA 2: tested',
                         'NUMERIC: passed')),
            ('draft', ('LEMMA 1: sound', 'LEMMA 2: sound', 'DRAFT: sound')),
            ('draft', ('PROOF: sound',)),
            ('lemmas', ('LEMMA 1: sound', 'LEMMA 2: sound', 'PROOF: sound',
                        'That is all.')),
            ('fidelity', ('FIDELITY: faithful',)),
            ('fidelity', ('FIDELITY: faithful', 'BASELINE: respected')),
            ('refutation', ('HYPOTHESES: satisfied', 'REFUTATION: maybe')),
            ('review', ('SIGNIFICANCE: SMALL', 'VERDICT: APPROVE')),
            ('review', ('VERDICT: APPROVE',)),
        ):
            with self.subTest(check=name, closing=closing):
                found = self._read(name, *closing)
                self.assertEqual(found.outcome, 'unread')
                self.assertFalse(found.passed)
                self.assertIn(f'{_check(name).report} does not end with',
                              found.reason)
                self.assertIn(_check(name).prompt, found.reason)
        self.assertEqual(
            informal_checks.read(_check('draft'), '', 2).outcome, 'unread')

    def test_a_reading_of_the_proof(self):
        for name in ('draft', 'lemmas'):
            found = self._read(name, 'LEMMA 1: sound', 'LEMMA 2: sound',
                               'PROOF: sound')
            self.assertTrue(found.passed)
            found = self._read(name, 'LEMMA 1: sound', 'LEMMA 2: gap',
                               'PROOF: gap')
            self.assertEqual(
                (found.outcome, found.reason, found.lemmas, found.wrong),
                ('failed', f'the reading `{name}` grades the proof gap: '
                 'Lemma 2 (gap)', (2,), False))
            found = self._read(name, 'LEMMA 1: wrong', 'LEMMA 2: gap',
                               'PROOF: wrong')
            self.assertEqual((found.lemmas, found.wrong), ((1, 2), True))
        # The structure fails though every lemma stands.
        found = self._read('draft', 'LEMMA 1: sound', 'LEMMA 2: sound',
                           'PROOF: gap')
        self.assertEqual(
            (found.outcome, found.reason, found.lemmas),
            ('failed', 'the reading `draft` grades the proof gap', ()))
        # A lemma with a gap under a line that says sound is no pass.
        found = self._read('draft', 'LEMMA 1: gap', 'LEMMA 2: sound',
                           'PROOF: sound')
        self.assertEqual((found.outcome, found.lemmas), ('failed', (1,)))

    def test_the_fidelity_of_the_statement(self):
        found = self._read('fidelity', 'BASELINE: respected',
                           'FIDELITY: faithful')
        self.assertTrue(found.passed)
        self.assertEqual(found.words, {
            'BASELINE': 'respected',
            'FIDELITY': 'faithful'
        })
        found = self._read('fidelity', 'BASELINE: respected',
                           'FIDELITY: differs')
        self.assertEqual(
            (found.outcome, found.reason, found.wrong),
            ('failed',
             'the English of the section "Statement" differs from the Lean '
             'statement', False))
        found = self._read('fidelity', 'BASELINE: crossed',
                           'FIDELITY: faithful')
        self.assertEqual(
            (found.outcome, found.reason, found.wrong),
            ('failed',
             'the value crosses the published bound of the other side', True))

    def test_the_refutation(self):
        found = self._read('refutation', 'HYPOTHESES: satisfied',
                           'REFUTATION: none')
        self.assertEqual((found.outcome, found.reason), ('passed', ''))
        found = self._read('refutation', 'HYPOTHESES: unknown',
                           'REFUTATION: none')
        self.assertEqual(
            (found.outcome, found.reason),
            ('passed', 'no instance that satisfies the hypotheses was given'))
        found = self._read('refutation', 'HYPOTHESES: satisfied',
                           'REFUTATION: found')
        self.assertEqual((found.outcome, found.wrong), ('failed', True))

    def test_the_two_reviews(self):
        for name in ('review', 'second'):
            found = self._read(name, 'SIGNIFICANCE: INCREMENTAL',
                               'VERDICT: APPROVE')
            self.assertTrue(found.passed)
            self.assertEqual(found.words, {
                'SIGNIFICANCE': 'INCREMENTAL',
                'VERDICT': 'APPROVE'
            })
            found = self._read(name, 'SIGNIFICANCE: KNOWN', 'VERDICT: REVISE')
            self.assertEqual((found.outcome, found.wrong), ('failed', False))
            self.assertIn('ends with VERDICT: REVISE', found.reason)
            found = self._read(name, 'SIGNIFICANCE: KNOWN', 'VERDICT: REJECT')
            self.assertEqual((found.outcome, found.wrong), ('failed', True))

    def test_the_drafts_of_a_round(self):
        with self.assertRaisesRegex(ValueError, 'read_round reads it'):
            self._read('round', 'PROOF: sound')
        lemmas = {'a_informal': 2, 'b_informal': 1}
        text = _report('RESULT: a_informal', 'LEMMA 1: sound', 'LEMMA 2: gap',
                       'PROOF: gap', 'RESULT: b_informal', 'LEMMA 1: sound',
                       'PROOF: sound')
        found = informal_checks.read_round(text, lemmas)
        self.assertEqual(sorted(found), ['a_informal', 'b_informal'])
        self.assertEqual(
            (found['a_informal'].outcome, found['a_informal'].lemmas),
            ('failed', (2,)))
        self.assertTrue(found['b_informal'].passed)
        self.assertEqual(found['b_informal'].check, 'round')
        # In the other order.
        text = _report('RESULT: b_informal', 'LEMMA 1: sound', 'PROOF: sound',
                       'RESULT: a_informal', 'LEMMA 1: sound', 'LEMMA 2: sound',
                       'PROOF: sound')
        found = informal_checks.read_round(text, lemmas)
        self.assertTrue(all(finding.passed for finding in found.values()))
        for closing in (
            ('RESULT: a_informal', 'LEMMA 1: sound', 'LEMMA 2: sound',
             'PROOF: sound'),
            ('RESULT: a_informal', 'LEMMA 1: sound', 'LEMMA 2: sound',
             'PROOF: sound', 'RESULT: c_informal', 'LEMMA 1: sound',
             'PROOF: sound'),
            ('RESULT: a_informal', 'LEMMA 1: sound', 'LEMMA 2: sound',
             'PROOF: sound', 'RESULT: a_informal', 'LEMMA 1: sound',
             'PROOF: sound'),
            ('LEMMA 1: sound', 'PROOF: sound'),
        ):
            with self.subTest(closing=closing):
                found = informal_checks.read_round(_report(*closing), lemmas)
                self.assertEqual(sorted(found), ['a_informal', 'b_informal'])
                self.assertEqual(
                    {finding.outcome for finding in found.values()}, {'unread'})
        # A group with a line too many or too few is not read.
        text = _report('RESULT: a_informal', 'LEMMA 1: sound', 'LEMMA 2: sound',
                       'PROOF: sound', 'A remark.', 'RESULT: b_informal',
                       'LEMMA 1: sound', 'PROOF: sound')
        found = informal_checks.read_round(text, lemmas)
        self.assertEqual(found['a_informal'].outcome, 'unread')
        self.assertTrue(found['b_informal'].passed)


if __name__ == '__main__':
    unittest.main()
