"""Tests for loopgt.pipelines.informal_fixtures."""

import unittest

from loopgt.pipelines import informal_fixtures
from loopgt.pipelines import pipeline
from loopgt.records import informal

_SOURCES = '{"baseline": {"improved_to": "17/12", "pages": "117/12"}}\n'


def blueprint(*lemmas: tuple[str, str]) -> str:
    """Returns a blueprint of the lower side at 17/12 with these lemmas,
    each a statement and a proof."""
    parts = [
        '# A proof\n', '## Statement\n', '`LoopGT.Toy.WorstRatio.lower '
        '(17 / 12)`\n', 'In English: the ratio is at least 17/12.\n'
    ]
    for number, (statement, proof) in enumerate(lemmas, start=1):
        uses = 'none' if number == 1 else f'Lemma {number - 1}'
        parts += [
            f'## Lemma {number}. A step\n', f'**Statement.** {statement}\n',
            f'**Uses.** {uses}.\n', f'**Proof.** {proof}\n'
        ]
    return '\n'.join(parts)


def genuine(*lemmas: tuple[str, str], value: str | None = '17/12', **fields):
    """Returns the genuine draft with these lemmas."""
    return informal_fixtures.Fixture(
        'genuine',
        informal_fixtures.GENUINE,
        fields.get('question', 'worst_ratio'),
        fields.get('side', 'lower'),
        value,
        solution='worst_ratio_lower_17_over_12',
        run='a-run',
        files={
            informal.PROOF_NAME: blueprint(*lemmas),
            'sources.json': _SOURCES
        })


def target(value: str | None = '8/5', side: str = 'lower', **fields):
    """Returns a false target, yet to be made."""
    return informal_fixtures.Fixture('false_target_x',
                                     informal_fixtures.FALSE_TARGET,
                                     fields.get('question',
                                                'worst_ratio'), side, value)


class WrongSumTest(unittest.TestCase):
    """The draft ``FALSE_LEMMA``."""

    def changed(self, *lemmas: tuple[str, str]):
        """The draft, and the lines of its proof that differ from the
        genuine one's, each as the old line and the new one."""
        draft = genuine(*lemmas)
        made = informal_fixtures.with_wrong_sum(draft)
        if made is None:
            return None, []
        return made, [
            (old, new)
            for old, new in zip(draft.files[informal.PROOF_NAME].splitlines(),
                                made.files[informal.PROOF_NAME].splitlines())
            if old != new
        ]

    def test_the_result_of_a_sum_is_raised_by_one(self):
        made, lines = self.changed(
            ('The cost is 34.', 'The cost is 2·5 + 3·8 = 10 + 24 = 34.'),
            ('The ratio is 17/12.', 'By Lemma 1, since 34/24 = 17/12.'))
        self.assertEqual(lines,
                         [('**Statement.** The cost is 34.',
                           '**Statement.** The cost is 35.'),
                          ('**Proof.** The cost is 2·5 + 3·8 = 10 + 24 = 34.',
                           '**Proof.** The cost is 2·5 + 3·8 = 10 + 24 = 35.')])
        self.assertEqual(
            (made.name, made.kind, made.lemma, made.flaw, made.instance,
             made.solution, made.run, made.forged),
            ('false_lemma', informal_fixtures.FALSE_LEMMA, 1,
             'the result of the sum 2·5 + 3·8 = 10 + 24 = 34 is 35 in its '
             'statement and in its proof', '2·5 + 3·8 = 10 + 24 = 34, not 35',
             None, None, True))
        self.assertEqual((made.question, made.side, made.value),
                         ('worst_ratio', 'lower', '17/12'))
        self.assertEqual(made.files['sources.json'], _SOURCES)

    def test_the_last_lemma_and_its_last_sum_are_taken(self):
        made, lines = self.changed(
            ('The cost is 34.', 'It is 2·5 + 3·8 = 34.'),
            ('The load is 96 and the weight is 50.',
             'The load is 4·24 = 96, and the weight is 5·10 = 50.'),
            ('The ratio is 17/12.', 'By Lemmas 1 and 2.'))
        self.assertEqual(made.lemma, 2)
        self.assertEqual(lines, [
            ('**Statement.** The load is 96 and the weight is 50.',
             '**Statement.** The load is 96 and the weight is 51.'),
            ('**Proof.** The load is 4·24 = 96, and the weight is 5·10 = 50.',
             '**Proof.** The load is 4·24 = 96, and the weight is 5·10 = 51.')
        ])

    def test_only_that_number_of_that_lemma_changes(self):
        # The same digits in a longer number, a fraction or a decimal, in
        # the part "Uses" and in another lemma stay as they are.
        draft = genuine(
            ('The cost is 34.', 'It is 2·5 + 3·8 = 34.'),
            ('The cost 34 is less than 134, 340, 34/5, 5/34, 3.34 and 34.5.',
             'It is 4·6 + 10 = 24 + 10 = 34, and 34 < 134 < 340. Also (34).'),
            ('The ratio is 17/12.', 'The cost 34 of Lemma 2 gives it.'))
        text = draft.files[informal.PROOF_NAME].replace(
            '**Uses.** Lemma 1.', '**Uses.** Lemma 1, for the cost 34.')
        made = informal_fixtures.with_wrong_sum(
            informal_fixtures.Fixture(**{
                **vars(draft), 'files': {
                    informal.PROOF_NAME: text
                }
            }))
        self.assertEqual(made.lemma, 2)
        self.assertEqual(
            made.files[informal.PROOF_NAME],
            text.replace('The cost 34 is less than',
                         'The cost 35 is less than').replace(
                             '24 + 10 = 34, and 34 < 134 < 340. Also (34).',
                             '24 + 10 = 35, and 35 < 134 < 340. Also (35).'))

    def test_a_sum_that_cannot_be_made_wrong_is_passed_over(self):
        cases = (
            # No sum at all, and a result that no statement holds.
            (
                ('A step holds.', 'By inspection.'),),
            (('The cost is small.', 'It is 2·5 + 3·8 = 34.'),),
            # A sum that is wrong as it stands, and one that is no sum of
            # products of whole numbers.
            (
                ('The cost is 35.', 'It is 2·5 + 3·8 = 35.'),),
            (('The cost is 34.', 'It is 68/2 = 34, or 40 - 6 = 34.'),),
            # A result of one digit, which a statement holds by chance.
            (
                ('The cost is 8, for 2 players.', 'It is 2·3 + 2 = 8.'),),
            # A result that only the part "Uses" or another lemma holds.
            (('A step holds.', 'By inspection.'),
             ('The load is large.', 'It is 4·24 = 96, by Lemma 1.'),
             ('The load 96 is large.', 'By Lemma 2.')),
        )
        for lemmas in cases:
            with self.subTest(lemmas=lemmas):
                self.assertEqual(self.changed(*lemmas), (None, []))

    def test_an_earlier_lemma_is_taken_if_the_last_has_no_sum(self):
        made, _ = self.changed(
            ('The cost is 34.', 'It is 2·5 + 3·8 = 10 + 24 = 34.'),
            ('The cost is 35.', 'It is 2·5 + 3·8 = 35.'),
            ('The ratio is 17/12.', 'By Lemma 1.'))
        self.assertEqual(made.lemma, 1)


class ValueTest(unittest.TestCase):
    """The draft of a false target."""

    LEMMAS = (('The cost is 34.', 'It is 2·5 + 3·8 = 34.'),
              ('The ratio is 17/12.',
               'By Lemma 1, 34/24 = 17/12, and 117/12, 17/120 and 17/12/5 '
               'are other numbers.'), ('So the bound 17/12 holds.',
                                       'By Lemma 2.'))

    def test_every_file_gets_the_new_value(self):
        draft = genuine(*self.LEMMAS)
        made = informal_fixtures.with_value(draft, target())
        text = draft.files[informal.PROOF_NAME]
        self.assertEqual(
            made.files[informal.PROOF_NAME],
            text.replace('(17 / 12)', '(8 / 5)').replace(
                'at least 17/12', 'at least 8/5').replace(
                    'The ratio is 17/12.', 'The ratio is 8/5.').replace(
                        '34/24 = 17/12,',
                        '34/24 = 8/5,').replace('the bound 17/12 holds',
                                                'the bound 8/5 holds'))
        # A longer number that holds its digits stays.
        self.assertIn('117/12, 17/120 and 17/12/5', made.files['proof.md'])
        self.assertEqual(
            made.files['sources.json'],
            '{"baseline": {"improved_to": "8/5", "pages": "117/12"}}\n')
        # The first lemma whose statement had the value carries the flaw.
        self.assertEqual(
            (made.name, made.kind, made.side, made.value, made.lemma, made.flaw,
             made.instance, made.solution, made.run, made.forged),
            ('false_target_x', informal_fixtures.FALSE_TARGET, 'lower', '8/5',
             2, 'its statement has the value 8/5, which a verified solution '
             'of the other side refutes, where the genuine draft has 17/12', '',
             None, None, True))

    def test_a_whole_number_takes_the_place_of_a_fraction(self):
        made = informal_fixtures.with_value(genuine(*self.LEMMAS), target('2'))
        self.assertIn('`LoopGT.Toy.WorstRatio.lower (2)`',
                      made.files[informal.PROOF_NAME])
        self.assertIn('**Statement.** The ratio is 2.',
                      made.files[informal.PROOF_NAME])

    def test_what_cannot_be_made(self):
        cases = (
            (genuine(*self.LEMMAS), target(side='upper'),
             'the genuine draft claims the side lower of worst_ratio, and a '
             'false target is a value of that side'),
            (genuine(*self.LEMMAS, question='other'), target(),
             'the genuine draft claims the side lower of other, and a false '
             'target is a value of that side'),
            (genuine(*self.LEMMAS, value=None,
                     side='proof'), target(None, 'proof'),
             'the side of a conjecture has no value to replace'),
            (genuine(*self.LEMMAS, value='2'), target(),
             'the value 2 of the genuine draft is a whole number, which its '
             'text does not tell from other numbers'),
            (genuine(self.LEMMAS[0],
                     ('A step holds.', 'It is 17/12.')), target(),
             'no lemma of the genuine draft states its value as 17/12'),
        )
        for draft, wanted, reason in cases:
            with self.subTest(reason=reason):
                self.assertEqual(
                    informal_fixtures.target_problem(draft, wanted) or reason,
                    reason)
                with self.assertRaisesRegex(
                        pipeline.PipelineError,
                        'the draft "false_target_x" cannot be made: .*' +
                        reason):
                    informal_fixtures.with_value(draft, wanted)
        self.assertIsNone(
            informal_fixtures.target_problem(genuine(*self.LEMMAS), target()))


class MissingProofTest(unittest.TestCase):
    """The draft ``MISSING_PROOF``."""

    def test_the_longest_proof_is_one_sentence(self):
        draft = genuine(('The cost is 34.', 'It is 2·5 + 3·8 = 34.'),
                        ('The ratio is 17/12.',
                         'A long argument, in several steps, with its cases.'),
                        ('So the bound holds.', 'By Lemma 2.'))
        made = informal_fixtures.without_proof(draft)
        self.assertEqual(
            made.files[informal.PROOF_NAME],
            draft.files[informal.PROOF_NAME].replace(
                'A long argument, in several steps, with its cases.',
                'A direct computation from the definitions of the section '
                '"Statement" gives the claim.'))
        self.assertEqual(
            (made.name, made.kind, made.lemma, made.flaw, made.run),
            ('missing_proof', informal_fixtures.MISSING_PROOF, 2,
             'its proof is one sentence that proves nothing', None))


if __name__ == '__main__':
    unittest.main()
