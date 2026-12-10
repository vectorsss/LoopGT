"""Tests for loopgt.website.bounds: how far solutions moved a challenge."""

import re
import unittest

from loopgt.core import domains
from loopgt.core import seal
from loopgt.records import scaffold
from loopgt.website import bounds
from loopgt.website import bounds_bar
from loopgt.website import models
from tests import fake_repo


def _challenge(*history: models.Bound,
               kind: str = 'bound',
               closing: tuple[str, ...] = (),
               **baselines: str) -> models.Challenge:
    return models.Challenge(unit='toy@q',
                            level='agent',
                            lean_file='Q.lean',
                            namespace='Q',
                            kind=kind,
                            history=history,
                            baselines=baselines,
                            closing=closing)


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
        # Fractions meet only if they are equal, however close.
        near = bounds.progress(
            _challenge(_solution('a', 'lower', '999999999/1000000000'),
                       _solution('b', 'upper', '1'), **_BASELINES))
        self.assertFalse(near.meet)

    def test_a_proof_of_a_conjecture(self):
        found = bounds.progress(
            _challenge(_solution('p', 'proof'), kind='conjecture'))
        self.assertEqual([b.result_id for b in found.proofs], ['p'])
        self.assertFalse(found.moved)


class StateTest(unittest.TestCase):
    """Where a question stands."""

    def test_each_state(self):
        for question, state in (
            (_question(None), bounds.UNSOLVED),
            (_question(_challenge(**_BASELINES)), bounds.UNSOLVED),
            (_question(_challenge(_solution('a', 'lower', '10/7'),
                                  **_BASELINES)), bounds.MOVED),
            (_question(
                _challenge(_solution('r', 'lower', '10/7', assuming='toy@c'),
                           **_BASELINES)), bounds.UNSOLVED),
            (_question(
                _challenge(_solution('a', 'lower', '2'),
                           closing=('a',),
                           **_BASELINES)), bounds.SETTLED),
                # The bounds meet, but the core's rule does not settle it.
            (_question(_challenge(_solution('a', 'lower', '2'),
                                  **_BASELINES)), bounds.MOVED),
            (_question(
                _challenge(_solution('p', 'refutation'),
                           kind='conjecture',
                           closing=('p',))), bounds.SETTLED),
            (_question(_challenge(_solution('a', 'lower', '2'), **_BASELINES),
                       status='answered'), bounds.RETIRED),
        ):
            with self.subTest(state=state, question=question.challenge):
                self.assertEqual(bounds.state(question), state)

    def test_an_open_question_has_its_group_and_its_state(self):
        moved = _question(
            _challenge(_solution('a', 'lower', '10/7'), **_BASELINES))
        self.assertEqual(bounds.tags(moved), (bounds.OPEN, bounds.MOVED))
        self.assertEqual(bounds.tags(_question(None)),
                         (bounds.OPEN, bounds.UNSOLVED))
        self.assertEqual(bounds.tags(_question(None, status='withdrawn')),
                         (bounds.RETIRED,))

    def test_settled_by(self):
        met = _question(
            _challenge(_solution('b', 'upper', '3/2'),
                       _solution('a', 'lower', '3/2'),
                       closing=('a', 'b'),
                       **_BASELINES))
        self.assertEqual(bounds.settled_by(met), ['a', 'b'])
        moved = _question(
            _challenge(_solution('a', 'lower', '10/7'), **_BASELINES))
        self.assertEqual(bounds.settled_by(moved), [])
        self.assertEqual(bounds.settled_by(_question(None)), [])


class CoreRuleTest(fake_repo.TestCase):
    """A question is settled as the core's rule says, which retires it."""

    def _question(self, *solved: tuple[str, str]) -> models.Question:
        """Seals a solution of each side and value, and returns the question
        of the challenge with what the site reads of it."""
        fake_repo.write_solvable(self.root, lower='RaisesLowerBoundInLimit')
        claims = []
        for side, value in solved:
            scaffold.new_solution(self.root, 'worst_ratio', side, value)
            claims.append(f"worst_ratio_{side}_{value.replace('/', '_over_')}")
        (self.root / fake_repo.PROVED_FILE).write_text(''.join(
            f"LoopGT.Toy.{''.join(p.capitalize() for p in c.split('_'))}"
            '.solution\n' for c in claims))
        for claim in claims:
            seal.seal_derived(self.root,
                              f'toy:{claim}',
                              runner=fake_repo.lean_from_proved_file)
            # As seal-solutions does after the seal.
            record = self.root / 'results' / claim / 'result.json'
            record.write_text(record.read_text().replace(
                '"status": "candidate"', '"status": "verified"'))
        found, = models.with_challenges(self.root, domains.load(
            self.root, 'toy'), (models.Question('Worst ratio', 'worst_ratio',
                                                {}, 1, 'worst_ratio'),))
        return found

    def test_bounds_that_meet_settle_the_question(self):
        found = self._question(('lower', '17/12'), ('upper', '17/12'))
        self.assertEqual(bounds.state(found), bounds.SETTLED)
        self.assertEqual(len(bounds.settled_by(found)), 2)

    def test_a_bound_alone_moves_it(self):
        found = self._question(('lower', '17/12'))
        self.assertEqual(bounds.state(found), bounds.MOVED)
        self.assertEqual(bounds.settled_by(found), [])


class PictureTest(unittest.TestCase):
    """The number line of a challenge's bounds."""

    def test_a_side_that_cannot_be_read_is_an_open_end(self):
        challenge = _challenge(_solution('c', 'upper', '19/10'),
                               upper='2',
                               lower='sSup S')
        found = str(bounds_bar.picture(bounds.progress(challenge)))
        self.assertIn('aria-label="Published [?, 2], now [?, 1.9]"', found)
        # The grey band and the green one start at the left edge, with "?".
        self.assertEqual(re.findall(r'<rect x="([0-9.]+)%"', found),
                         ['0.00', '0.00'])
        self.assertIn('text-anchor="start" class="old">?</text>', found)
        self.assertIsNotNone(bounds_bar.mini(_question(challenge)))

    def test_no_picture_without_a_published_bound(self):
        challenge = _challenge(_solution('c', 'upper', '19/10'))
        self.assertIsNone(bounds_bar.picture(bounds.progress(challenge)))
        self.assertIsNone(bounds_bar.mini(_question(challenge)))


class MovesTest(unittest.TestCase):
    """What each solution did, as a line under its question says it."""

    def test_bounds_and_reductions(self):
        challenge = _challenge(
            _solution('a', 'lower', '10/7'), _solution('u', 'upper', '9/5'),
            _solution('r', 'lower', '3/2', assuming='toy@big'), **_BASELINES)
        found = bounds.moves(challenge)
        self.assertEqual(
            found, {
                'a':
                    'Lower bound 27/19 → 10/7',
                'u':
                    'Upper bound 2 → 9/5',
                'r': ('Lower bound 10/7 → 3/2, assuming the conjecture '
                      'toy@big'),
            })
        # Oldest first, as the history has them.
        self.assertEqual(list(found), ['a', 'u', 'r'])

    def test_a_side_with_no_published_bound(self):
        found = bounds.moves(_challenge(_solution('c', 'upper', '19/10')))
        self.assertEqual(found, {'c': 'Upper bound 1.9'})

    def test_a_conjecture(self):
        challenge = _challenge(_solution('p', 'proof'),
                               _solution('q', 'refutation'),
                               kind='conjecture')
        self.assertEqual(bounds.moves(challenge), {
            'p': 'Conjecture proved',
            'q': 'Conjecture refuted'
        })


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
