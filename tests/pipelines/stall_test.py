"""Tests for loopgt.pipelines.stall."""

import unittest

from loopgt.pipelines import stall

_REVIEW = """# Setup review

| Definition | Source | Verdict |
|---|---|---|
| `Game.Valid` | Section 2 | REVISE |

## Required changes

1.  [setup] Require at least one player in `Game.Valid`. Section 2 defines
    the player set as `N = {1, ..., n}`.
    Done when: `Game.Valid` has the field `0 < G.numPlayers`.
2.  [fixture] **R2: a forged fixture for the sign test.** Replace
    `forged/negative_slope.json`.
    *   It also fails the ratio test.
3.  Name the sign condition in the docstring of `checkers.py`.
4.  [style] Shorten the module docstring.

## Suggestions

1.  [fixture] Add a mutant that tests only player 0.

## Open choices

none

VERDICT: REVISE
"""


def _round(*changes, verdict='REVISE'):
    return stall.Round(
        source='run',
        verdict=verdict,
        changes=tuple(
            stall.Change(kind=kind, title=title) for kind, title in changes))


class RequiredChangesTest(unittest.TestCase):
    """Parsing the section "Required changes" of a review."""

    def test_items_with_kinds_and_titles(self):
        self.assertEqual(stall.required_changes(_REVIEW), (
            stall.Change('setup', 'Require at least one player in '
                         '`Game.Valid`'),
            stall.Change('fixture', 'R2: a forged fixture for the sign test'),
            stall.Change(
                'untagged', 'Name the sign condition in the '
                'docstring of `checkers.py`'),
            stall.Change('untagged', '[style] Shorten the module docstring'),
        ))

    def test_none_and_missing_section(self):
        self.assertEqual(
            stall.required_changes('## Required changes\n\nnone\n\n'
                                   'VERDICT: APPROVE\n'), ())
        self.assertEqual(
            stall.required_changes('## Required changes\n\nNone.\n'), ())
        self.assertEqual(stall.required_changes('VERDICT: APPROVE\n'), ())

    def test_bold_heading_and_verdict_end_the_section(self):
        text = ('**Required changes**\n\n1.  [proof] Fix the proof of '
                'Lemma 2.\n\nSIGNIFICANCE: KNOWN\nVERDICT: REVISE\n')
        self.assertEqual(stall.required_changes(text),
                         (stall.Change('proof', 'Fix the proof of Lemma 2'),))

    def test_a_change_of_a_calibration_and_its_whole_text(self):
        text = ('## Required changes\n\n1.  [calibration] Add a target. It '
                'tests the instance\n    of `calibration.json`.\n'
                '    Done when: it does.\n\nVERDICT: REVISE\n')
        changes = stall.required_changes(text)
        self.assertEqual(changes,
                         (stall.Change('calibration', 'Add a target'),))
        change = changes[0]
        self.assertEqual(
            change.text, 'Add a target. It tests the instance of '
            '`calibration.json`. Done when: it does.')

    def test_long_title_is_cut(self):
        text = '## Required changes\n\n1.  [wording] ' + 'word ' * 60
        changes = stall.required_changes(text)
        self.assertEqual(len(changes), 1)
        change = changes[0]
        self.assertLessEqual(len(change.title), 120)
        self.assertTrue(change.title.endswith('...'))

    def test_read_round_takes_the_verdict(self):
        review = stall.read_round('run-1', _REVIEW)
        self.assertEqual(review.verdict, 'REVISE')
        self.assertEqual(len(review.changes), 4)
        self.assertEqual(stall.read_round('run-2', None),
                         stall.Round('run-2', None, ()))


class RecurrencesTest(unittest.TestCase):
    """Finding required changes that more than one round asked for."""

    def test_similar_title_of_the_same_kind_recurs(self):
        rounds = [
            _round(('setup', 'Require at least one player in Game.Valid')),
            _round(
                ('fixture', 'Add a forged fixture with a repeated facility')),
            _round(('setup', 'Require at least one player in the Valid')),
        ]
        found = stall.recurrences(rounds)
        self.assertEqual(len(found), 1)
        recurrence = found[0]
        self.assertEqual(recurrence.kind, 'setup')
        self.assertEqual(recurrence.rounds, (1, 3))

    def test_other_kind_or_other_words_do_not_recur(self):
        rounds = [
            _round(
                ('fixture', 'Add a forged fixture with a repeated facility')),
            _round(('fixture', 'Replace the data of not_an_equilibrium.json'),
                   ('wording', 'Add a forged fixture with a repeated '
                    'facility')),
        ]
        self.assertEqual(stall.recurrences(rounds), [])

    def test_two_items_of_one_round_are_not_a_recurrence(self):
        rounds = [
            _round(('setup', 'Require at least one player'),
                   ('setup', 'Require at least one player')),
        ]
        self.assertEqual(stall.recurrences(rounds), [])


class RenderTest(unittest.TestCase):
    """The stall report."""

    def test_table_by_kind_and_recurrence(self):
        rounds = [
            stall.read_round('run-1', _REVIEW),
            _round(('setup', 'Require at least one player in `Game.Valid`')),
            _round(verdict='APPROVE'),
        ]
        report = stall.render('toy', rounds)
        lines = report.splitlines()
        self.assertEqual(lines[0],
                         'Required changes of toy per review round, by kind:')
        self.assertEqual(lines[2].split(), [
            'round', 'review', 'verdict', 'setup', 'fixture', 'untagged',
            'total'
        ])
        self.assertEqual(lines[3].split(),
                         ['1', 'run-1', 'REVISE', '1', '1', '2', '4'])
        self.assertEqual(lines[4].split(),
                         ['2', 'run', 'REVISE', '1', '0', '0', '1'])
        self.assertEqual(lines[5].split(),
                         ['3', 'run', 'APPROVE', '0', '0', '0', '0'])
        self.assertIn('1 required change(s) recurred:', report)
        self.assertIn('[setup] rounds 1, 2', report)

    def test_no_recurrence_and_no_rounds(self):
        report = stall.render('toy', [_round(('proof', 'Fix the proof'))])
        self.assertIn('No required change recurred.', report)
        self.assertIn('no review was kept', stall.render('toy', []))


if __name__ == '__main__':
    unittest.main()
