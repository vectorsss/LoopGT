"""Tests for loopgt.website.bounds: how far solutions moved a challenge."""

import unittest

from loopgt.website import bounds
from loopgt.website import models


def _challenge(*history: models.Bound,
               kind: str = 'bound',
               **baselines: str) -> models.Challenge:
    return models.Challenge(unit='toy@q',
                            level='agent',
                            lean_file='Q.lean',
                            namespace='Q',
                            kind=kind,
                            history=history,
                            baselines=baselines)


def _question(challenge: models.Challenge | None,
              status: str = bounds.OPEN) -> models.Question:
    return models.Question(title='Tree *games*',
                           anchor='q',
                           parts={},
                           number=3,
                           status=status,
                           challenge=challenge)


def _solution(result_id: str,
              side: str,
              value: str = '',
              **fields) -> models.Bound:
    return models.Bound(side=side, value=value, result_id=result_id, **fields)


_BASELINES = {'lower': '27 / 19', 'upper': '2'}


class ParseTest(unittest.TestCase):
    """Values written in Lean or in a record."""

    def test_values_that_it_reads(self):
        for expression, shown in (('2', '2'), ('(-3)', '-3'),
                                  ('27 / 19', '27/19'), ('(6/4)', '3/2'),
                                  ('287/200', '287/200'), ('7/4', '7/4'),
                                  ('3/10', '0.3'), ('Real.sqrt (5/2)',
                                                    '√(5/2)'), ('Real.sqrt (2)',
                                                                '√(2)')):
            with self.subTest(expression=expression):
                found = bounds.parse(expression)
                self.assertEqual(found.shown if found else None, shown)

    def test_values_that_it_does_not_read(self):
        for expression in ('', 'sSup S', '1 / 0', '1.5', 'x', 'Real.sqrt 2'):
            with self.subTest(expression=expression):
                self.assertIsNone(bounds.parse(expression))

    def test_approximate(self):
        self.assertEqual(bounds.parse('27/19').approximate, '1.421')
        self.assertEqual(bounds.parse('2').approximate, '')


class ProgressTest(unittest.TestCase):
    """The bounds of a challenge, published and now."""

    def test_without_solutions(self):
        found = bounds.progress(_challenge(**_BASELINES))
        self.assertEqual({
            k: v.shown for k, v in found.published.items()
        }, {
            'lower': '27/19',
            'upper': '2'
        })
        self.assertEqual(found.best, found.published)
        self.assertFalse(found.moved)
        self.assertFalse(found.meet)

    def test_the_best_of_each_side(self):
        found = bounds.progress(
            _challenge(_solution('a', 'lower', '10/7'),
                       _solution('b', 'lower', '7/5'),
                       _solution('c', 'upper', '19/10'), **_BASELINES))
        self.assertTrue(found.moved)
        self.assertEqual(found.best['lower'].shown, '10/7')
        # A denominator that is a power of ten is written as a decimal.
        self.assertEqual(found.best['upper'].shown, '1.9')
        self.assertEqual(found.best_from, {'lower': 'a', 'upper': 'c'})
        # A worse solution keeps the step, with the bound it did not beat.
        self.assertEqual([s.before.shown for s in found.steps],
                         ['27/19', '10/7', '2'])

    def test_a_reduction_moves_no_bound(self):
        found = bounds.progress(
            _challenge(_solution('r', 'lower', '3/2', assuming='toy@big'),
                       **_BASELINES))
        self.assertFalse(found.moved)
        self.assertEqual(found.best['lower'].shown, '27/19')
        self.assertEqual(found.best_from, {})
        self.assertEqual(len(found.steps), 1)

    def test_the_bounds_meet(self):
        found = bounds.progress(
            _challenge(_solution('a', 'lower', '3/2'),
                       _solution('b', 'upper', '6/4'), **_BASELINES))
        self.assertTrue(found.meet)
        self.assertEqual(found.gap(found.best), 0)

    def test_a_proof_of_a_conjecture(self):
        found = bounds.progress(
            _challenge(_solution('p', 'proof'), kind='conjecture'))
        self.assertEqual([b.result_id for b in found.proofs], ['p'])
        self.assertFalse(found.moved)


class StateTest(unittest.TestCase):
    """Where a question stands."""

    def test_each_state(self):
        for question, state in (
            (_question(None), bounds.OPEN),
            (_question(_challenge(**_BASELINES)), bounds.OPEN),
            (_question(_challenge(_solution('a', 'lower', '10/7'),
                                  **_BASELINES)), bounds.MOVED),
            (_question(
                _challenge(_solution('r', 'lower', '10/7', assuming='toy@c'),
                           **_BASELINES)), bounds.OPEN),
            (_question(_challenge(_solution('a', 'lower', '2'),
                                  **_BASELINES)), bounds.SETTLED),
            (_question(
                _challenge(_solution('p', 'refutation'),
                           kind='conjecture')), bounds.SETTLED),
            (_question(_challenge(_solution('a', 'lower', '2'), **_BASELINES),
                       status='answered'), bounds.RETIRED),
        ):
            with self.subTest(state=state, question=question.challenge):
                self.assertEqual(bounds.state(question), state)

    def test_settled_by(self):
        met = _question(
            _challenge(_solution('b', 'upper', '3/2'),
                       _solution('a', 'lower', '3/2'), **_BASELINES))
        self.assertEqual(bounds.settled_by(met), ['a', 'b'])
        moved = _question(
            _challenge(_solution('a', 'lower', '10/7'), **_BASELINES))
        self.assertEqual(bounds.settled_by(moved), [])
        self.assertEqual(bounds.settled_by(_question(None)), [])


class SolutionTitlesTest(unittest.TestCase):
    """The title of each solution."""

    def test_titles(self):
        challenge = _challenge(
            _solution('a', 'lower', '10/7'),
            _solution('r', 'lower', '3/2', assuming='toy@big'),
            _solution('p', 'refutation'), **_BASELINES)
        found = bounds.solution_titles([(_question(challenge), challenge)])
        self.assertEqual(
            found, {
                'a': 'Q3 · Tree games: lower bound 27/19 → 10/7',
                'r': ('Q3 · Tree games: lower bound 10/7 → 3/2, assuming the '
                      'conjecture toy@big'),
                'p': 'Q3 · Tree games: refuted',
            })


if __name__ == '__main__':
    unittest.main()
