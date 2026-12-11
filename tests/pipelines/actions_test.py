"""Tests for loopgt.pipelines.actions: the menu and a decision."""

import unittest

from loopgt.pipelines import actions

ROUND = actions.Action('solve_round', actions.ROUND, 'A round of Solvers.')
PLAN = actions.Action('plan', actions.RUN, 'One planner.')
SIDES = actions.Argument('sides',
                         actions.CHOICES,
                         'The direction of each Solver.',
                         choices=('lower', 'upper'),
                         most=3)
QUERY = actions.Argument('query',
                         actions.TEXT,
                         'What to look for.',
                         longest=20,
                         required=True)
MENU = (actions.Offer(PLAN), actions.Offer(ROUND, (SIDES,), now='no plan.'),
        actions.Offer(actions.STOP))


class ArgumentTest(unittest.TestCase):
    """What an argument takes."""

    def test_a_list_out_of_the_choices(self):
        self.assertEqual(SIDES.problems(['upper']), [])
        self.assertEqual(SIDES.problems(['upper', 'upper', 'lower']), [])

    def test_what_is_no_list_of_the_choices(self):
        for value, words in (
            ('upper', 'is no list of texts'),
            (['upper', 3], 'is no list of texts'),
            ([], 'has 0 value(s), and takes 1 to 3'),
            (['upper'] * 4, 'has 4 value(s), and takes 1 to 3'),
            (['proof', 'upper', 'aside'], 'takes lower, upper, not aside, '
             'proof'),
        ):
            with self.subTest(value=value):
                self.assertEqual(SIDES.problems(value), [f'"sides" {words}'])

    def test_a_text_of_a_bounded_length(self):
        self.assertEqual(QUERY.problems('price of anarchy'), [])
        self.assertEqual(QUERY.problems('  '), ['"query" is no text'])
        self.assertEqual(QUERY.problems(7), ['"query" is no text'])
        self.assertEqual(QUERY.problems('x' * 21),
                         ['"query" is longer than 20 characters'])


class ChoiceTest(unittest.TestCase):
    """An argument that takes one value out of a few."""

    ARGUMENT = actions.Argument('question',
                                actions.CHOICE,
                                'The question to work on.',
                                choices=('first', 'second'),
                                required=True)

    def test_a_value_of_the_choices_passes(self):
        self.assertEqual(self.ARGUMENT.problems('second'), [])

    def test_another_value_does_not(self):
        for value in ('third', ['first'], None, 1):
            with self.subTest(value=value):
                self.assertEqual(self.ARGUMENT.problems(value),
                                 ['"question" takes one of first, second'])

    def test_the_menu_shows_the_values(self):
        self.assertEqual(
            self.ARGUMENT.line(),
            '`question` (required): one of "first", "second". The question '
            'to work on.')

    def test_a_task_is_a_cost_of_its_own(self):
        action = actions.Action('solve', actions.TASK, 'Works on a question.')
        self.assertEqual(actions.render([actions.Offer(action)]), [
            '*   `solve` (costs a task of its own, with its rounds of runs). '
            'Works on a question.'
        ])


class ProblemsTest(unittest.TestCase):
    """Whether a decision is on the menu."""

    def problems(self, action, **arguments):
        """Why a decision for an action is not on the menu."""
        return actions.problems(MENU,
                                actions.Decision(action, arguments, 'because'))

    def test_what_the_menu_offers_passes(self):
        self.assertEqual(self.problems('plan'), [])
        self.assertEqual(self.problems('solve_round'), [])
        self.assertEqual(self.problems('solve_round', sides=['upper']), [])
        self.assertEqual(self.problems('stop'), [])

    def test_an_action_that_is_not_offered_is_refused(self):
        self.assertEqual(self.problems('deliver'), [
            'the action "deliver" is not on the menu (plan, solve_round, '
            'stop)'
        ])

    def test_an_argument_that_the_offer_does_not_have_is_refused(self):
        self.assertEqual(self.problems('plan', sides=['upper']),
                         ['"plan" takes no argument "sides" now'])
        self.assertEqual(self.problems('stop', why='done'),
                         ['"stop" takes no argument "why" now'])

    def test_a_value_that_the_argument_does_not_take_is_refused(self):
        self.assertEqual(self.problems('solve_round', sides=['proof']),
                         ['"sides" takes lower, upper, not proof'])

    def test_a_required_argument_must_be_given(self):
        menu = (actions.Offer(PLAN, (QUERY,)),)
        self.assertEqual(
            actions.problems(menu, actions.Decision('plan', {}, 'because')),
            ['"plan" needs its argument "query"'])


class ParseTest(unittest.TestCase):
    """The form of ``decision.json``."""

    def test_a_decision(self):
        decision, wrong = actions.parse({
            'action': ' solve_round ',
            'arguments': {
                'sides': ['upper']
            },
            'why': ' The lower side stalls. '
        })
        self.assertEqual(wrong, [])
        self.assertEqual(
            decision,
            actions.Decision('solve_round', {'sides': ['upper']},
                             'The lower side stalls.'))

    def test_arguments_may_be_left_out(self):
        for found in ({
                'action': 'stop',
                'why': 'Done.'
        }, {
                'action': 'stop',
                'arguments': None,
                'why': 'Done.'
        }):
            decision, wrong = actions.parse(found)
            self.assertEqual(wrong, [])
            self.assertEqual(decision, actions.Decision('stop', {}, 'Done.'))

    def test_what_is_no_decision(self):
        for found, words in (
            (None, 'the decision is no object'),
            ([], 'the decision is no object'),
            ({
                'why': 'x'
            }, 'the decision names no "action"'),
            ({
                'action': 'stop'
            }, 'the decision gives no reason, "why"'),
            ({
                'action': 'stop',
                'why': '  '
            }, 'the decision gives no reason, "why"'),
            ({
                'action': 'stop',
                'why': 'x' * (actions.LONGEST_WHY + 1)
            }, f'"why" is longer than {actions.LONGEST_WHY} characters'),
            ({
                'action': 'stop',
                'arguments': ['upper'],
                'why': 'x'
            }, '"arguments" is no object'),
            ({
                'action': 'stop',
                'why': 'x',
                'then': 'solve_round'
            }, 'the decision has other fields: then'),
        ):
            with self.subTest(found=found):
                decision, wrong = actions.parse(found)
                self.assertIsNone(decision)
                self.assertEqual(wrong, [words])


class RenderTest(unittest.TestCase):
    """The menu, as whoever decides reads it."""

    def test_each_offer_has_its_cost_and_its_arguments(self):
        lines = actions.render(MENU)
        self.assertEqual(lines[0], '*   `plan` (costs one run). One planner.')
        self.assertEqual(
            lines[1], '*   `solve_round` (costs a round of runs). A round of '
            'Solvers. Now: no plan.')
        self.assertEqual(
            lines[2], '    *   `sides` (optional): a list of 1 to 3 of '
            '"lower", "upper". The direction of each Solver.')
        self.assertTrue(lines[3].startswith('*   `stop` (costs nothing). '))
        self.assertEqual(
            QUERY.line(), '`query` (required): a text of at most 20 '
            'characters. What to look for.')

    def test_stop_is_an_action_without_cost(self):
        self.assertEqual(actions.STOP.cost, actions.NONE)
        self.assertEqual(actions.names(MENU), ['plan', 'solve_round', 'stop'])
        self.assertIsNone(actions.offered(MENU, 'deliver'))


if __name__ == '__main__':
    unittest.main()
