"""Tests for loopgt.records.informal, and for the ledger's rules of informal
results."""

import fractions
import json
import unittest
from unittest import mock

from loopgt.core import challenges
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.pipelines import solve
from loopgt.records import informal
from loopgt.records import ledger
from loopgt.records import solution_records
from tests import fake_repo

QUESTION = 'worst_ratio'
UNIT = f'toy@{QUESTION}'
_RESEARCH_RUN = '20261121T152409Z-solver-claude-code-5636'
_REVIEW_RUN = '20261121T154648Z-reviewer-claude-code-9ff9'
APPROVED = {
    'review_verdict': 'APPROVE',
    'review_significance': 'INCREMENTAL',
    'research_run': _RESEARCH_RUN,
    'review_run': _REVIEW_RUN,
}


def value(text: str | None) -> fractions.Fraction | None:
    """Reads a value as a record writes it."""
    return None if text is None else fractions.Fraction(text)


def blueprint(proposition: str, lemmas: int = 2) -> str:
    """Returns a ``proof.md`` with the form of a blueprint."""
    parts = [
        '# A proof\n', '## Statement\n', f'`{proposition}`\n',
        'In English: the ratio of every valid instance is at most the '
        'value.\n'
    ]
    for number in range(1, lemmas + 1):
        uses = 'none' if number == 1 else f'Lemma {number - 1}'
        parts += [
            f'## Lemma {number}. A step\n', '**Statement.** A step holds.\n',
            f'**Uses.** {uses}.\n', '**Proof.** By inspection.\n'
        ]
    return '\n'.join(parts)


class InformalTestCase(fake_repo.TestCase):
    """A sealed, calibrated challenge, a bound with two sides, and results
    of it."""
    kind = 'bound'
    lower = 'RaisesLowerBound'
    value_type = 'Rat'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root,
                                 kind=self.kind,
                                 lower=self.lower,
                                 value_type=self.value_type)

    def write_informal(self, side: str, number: str | None, **fields) -> str:
        """Writes an informal result as the generator writes it, with a
        blueprint, and returns its id. ``fields`` replace fields of its
        record."""
        record = informal.record(self.root, 'toy', QUESTION, side,
                                 value(number))
        record.update(fields)
        folder = self.root / 'results' / record['id']
        folder.mkdir(parents=True, exist_ok=True)
        (folder / 'result.json').write_text(json.dumps(record))
        (folder / informal.CLAIM_NAME).write_text(
            informal.claim_text(self.root, 'toy', QUESTION, side,
                                value(number)))
        (folder / informal.PROOF_NAME).write_text(
            blueprint(informal.expression('toy', QUESTION, side,
                                          value(number))))
        return record['id']

    def write_solution(self,
                       side: str,
                       number: str | None,
                       status: str = 'verified') -> str:
        """Writes a solution of the challenge with a status, and returns its
        claim."""
        claim = solutions.claim_name(QUESTION, side, value(number))
        solution = solutions.Solution('toy', claim, QUESTION, side,
                                      value(number))
        for name, text in solution_records.texts(self.root, solution,
                                                 {}).items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        path = self.root / 'results' / claim / 'result.json'
        record = json.loads(path.read_text())
        record['status'] = status
        path.write_text(json.dumps(record))
        return claim

    def result(self, result_id: str) -> ledger.Result:
        """Returns a record of the ledger."""
        found, problems = ledger.load_all(self.root)
        self.assertEqual(problems, [])
        return {result.result_id: result for result in found}[result_id]

    def problems(self, result_id: str) -> list[str]:
        """What the ledger says of a result, without its id."""
        return [
            problem.split(': ', 1)[1]
            for problem in ledger.validate(self.root, self.result(result_id))
        ]

    def states(self) -> dict[str, tuple]:
        """The state of every informal result: its name, and by what."""
        found = informal.states(self.root, ledger.load_all(self.root)[0])
        return {name: (state.name, state.by) for name, state in found.items()}


class RecordTest(InformalTestCase):
    """What an informal result's record and files must be."""

    def test_what_the_generator_writes_passes(self):
        name = self.write_informal('upper', '3/2')
        self.assertEqual(name, 'worst_ratio_upper_3_over_2_informal')
        self.assertEqual(self.problems(name), [])
        record = json.loads(
            (self.root / 'results' / name / 'result.json').read_text())
        self.assertEqual(record['trust_level'], 'I')
        self.assertEqual(
            record['title'],
            'Q1: an upper bound below the published one: 3/2, in '
            'natural language')
        self.assertEqual(
            record[informal.KEY], {
                'challenge': UNIT,
                'side': 'upper',
                'value': '3/2',
                'sealed': informal.digests(self.root, 'toy', QUESTION),
            })
        self.assertEqual(len(record[informal.KEY]['sealed']), 2)
        claim = (self.root / 'results' / name / 'claim.md').read_text()
        self.assertIn('`LoopGT.Toy.Challenges.WorstRatio.upper (3 / 2)`', claim)
        self.assertIn(fake_repo.BASELINE, claim)
        self.assertIn('agents check it, and Lean does not', claim)

    def test_a_review_changes_nothing_of_the_rules(self):
        name = self.write_informal('upper', '3/2', **APPROVED)
        self.assertEqual(self.problems(name), [])
        name = self.write_informal('lower', '5/4', status='rejected')
        self.assertEqual(self.problems(name), [])

    def test_no_status_says_that_a_check_passed(self):
        for status in ('verified', 'approved', 'accepted', 'evidence'):
            with self.subTest(status=status):
                name = self.write_informal('upper',
                                           '3/2',
                                           status=status,
                                           **APPROVED)
                self.assertTrue(
                    any('its status is one of candidate, rejected' in problem
                        for problem in self.problems(name)),
                    self.problems(name))

    def test_it_names_no_theorem_and_has_no_claim_unit(self):
        name = self.write_informal('upper',
                                   '3/2',
                                   lean_theorem='LoopGT.Toy.something')
        self.assertIn('trust level I names no lean_theorem',
                      self.problems(name))
        fake_repo.write_claim(self.root, claim=name)
        self.assertTrue(
            any('an informal result has no claim unit' in problem
                for problem in self.problems(name)), self.problems(name))

    def test_the_key_has_its_form(self):
        good = informal.record(self.root, 'toy', QUESTION, 'upper',
                               value('3/2'))[informal.KEY]
        cases = (
            (None, 'is an object with the keys'),
            ({
                **good, 'more': 1
            }, 'is an object with the keys'),
            ({
                **good, 'challenge': f'other@{QUESTION}'
            }, 'is a challenge of the result\'s domain'),
            ({
                **good, 'challenge': 3
            }, 'is a challenge of the result\'s domain'),
            ({
                **good, 'side': 'middle'
            }, '"informal_of.side" is one of'),
            ({
                **good, 'value': '1.5'
            }, '"informal_of.value":'),
            ({
                **good, 'value': None
            }, '"informal_of.value":'),
            ({
                **good, 'sealed': {}
            }, '"informal_of.sealed" is an object'),
            ({
                **good, 'sealed': {
                    'a': 'b'
                }
            }, '"informal_of.sealed" is an object'),
            ({
                **good, 'sealed': {
                    'domains/toy/domain.json': 'a' * 64
                }
            }, '"informal_of.sealed" names the content files'),
            ({
                **good, 'side': 'proof',
                'value': None
            }, 'has no side "proof"; it has lower, upper'),
            ({
                **good, 'challenge': 'toy@no_such_question'
            }, 'does not load'),
        )
        for number, (key, expected) in enumerate(cases):
            with self.subTest(key=key):
                name = self.write_informal('upper', f'{number + 2}/7',
                                           **{informal.KEY: key})
                found = self.problems(name)
                self.assertTrue(any(expected in problem for problem in found),
                                found)

    def test_the_id_is_the_solutions_with_its_suffix(self):
        name = self.write_informal('upper', '3/2')
        folder = self.root / 'results' / name
        record = json.loads((folder / 'result.json').read_text())
        record['id'] = 'worst_ratio_upper_3_over_2'
        folder = folder.rename(self.root / 'results' / record['id'])
        (folder / 'result.json').write_text(json.dumps(record))
        self.assertIn(f'the id of this informal result is "{name}"',
                      self.problems(record['id']))

    def test_what_is_generated_is_compared(self):
        for field in ('title', 'result_class', 'claim'):
            with self.subTest(field=field):
                name = self.write_informal('upper', '3/2',
                                           **{field: 'property'})
                self.assertTrue(
                    any(
                        problem.startswith(f'"{field}" is generated')
                        for problem in self.problems(name)),
                    self.problems(name))
        name = self.write_informal('lower', '5/4')
        claim = self.root / 'results' / name / 'claim.md'
        claim.write_text(claim.read_text() + '\nIt is also optimal.\n')
        self.assertTrue(
            any(
                problem.startswith('claim.md is generated')
                for problem in self.problems(name)), self.problems(name))

    def test_the_proof_is_a_blueprint(self):
        name = self.write_informal('upper', '3/2')
        proof = self.root / 'results' / name / 'proof.md'
        proof.write_text('# A proof\n\nIt is clear.\n')
        self.assertEqual(self.problems(name),
                         ['proof.md: its first section is "## Statement"'])
        proof.unlink()
        self.assertEqual(self.problems(name), ['proof.md is missing'])

    def test_a_question_without_a_number_has_no_record(self):
        (self.root / 'domains' / 'toy' / 'questions.json').write_text('{}')
        self.assertIsNone(
            informal.record(self.root, 'toy', QUESTION, 'upper', value('3/2')))
        self.assertIsNone(
            informal.claim_text(self.root, 'toy', QUESTION, 'upper',
                                value('3/2')))

    def test_another_result_does_not_have_the_key(self):
        claim = self.write_solution('upper', '3/2', status='candidate')
        path = self.root / 'results' / claim / 'result.json'
        record = json.loads(path.read_text())
        record[informal.KEY] = {}
        path.write_text(json.dumps(record))
        self.assertIn(
            '"informal_of" is the key of an informal result, at trust level I',
            self.problems(claim))


class TypedValueTest(InformalTestCase):
    """A bound whose values are natural numbers."""
    value_type = 'Nat'

    def test_a_value_has_the_type_of_its_side(self):
        self.assertEqual(self.problems(self.write_informal('upper', '3')), [])
        name = self.write_informal('upper', '3/2')
        self.assertTrue(
            any(
                problem.startswith('"informal_of.value":')
                for problem in self.problems(name)), self.problems(name))


class ProofTest(unittest.TestCase):
    """The form of a blueprint."""
    proposition = 'LoopGT.Toy.Challenges.WorstRatio.upper (3 / 2)'

    def problems(self, text: str) -> list[str]:
        """What is wrong with a blueprint of the proposition."""
        return informal.proof_problems(text, self.proposition)

    def test_a_blueprint(self):
        self.assertEqual(self.problems(blueprint(self.proposition, 3)), [])
        fenced = blueprint(self.proposition).replace(
            f'`{self.proposition}`', f'```lean\n{self.proposition}\n```')
        self.assertEqual(self.problems(fenced), [])

    def test_the_statement_comes_first_and_quotes_the_proposition(self):
        text = blueprint(self.proposition)
        self.assertEqual(
            self.problems(text.replace('## Statement', '## Overview')),
            ['its first section is "## Statement"'])
        self.assertEqual(self.problems('No section.'),
                         ['its first section is "## Statement"'])
        found = self.problems(text.replace('(3 / 2)', '(5 / 3)'))
        self.assertEqual(len(found), 1)
        self.assertIn('quotes the Lean proposition', found[0])

    def test_lemmas_follow_numbered_from_one(self):
        self.assertEqual(self.problems(blueprint(self.proposition, 0)), [
            'lemmas follow the statement, each a section '
            '"## Lemma <number>. <name>"'
        ])
        text = blueprint(self.proposition).replace('## Lemma 2.', '## Lemma 3.')
        self.assertEqual(self.problems(text), [
            'section 2 after the statement is "## Lemma 2. <name>", not '
            '"## Lemma 3. A step"'
        ])
        text = blueprint(self.proposition) + '\n## Remarks\n\nNone.\n'
        self.assertIn('section 3 after the statement', self.problems(text)[0])

    def test_a_lemma_has_its_parts_and_uses_earlier_lemmas(self):
        text = blueprint(self.proposition)
        self.assertEqual(
            self.problems(text.replace('**Proof.** By inspection.', '', 1)), [
                'Lemma 1 has the parts **Statement.**, **Uses.**, '
                '**Proof.**, in that order'
            ])
        self.assertEqual(self.problems(text.replace('**Uses.** none.', '')), [
            'Lemma 1 has the parts **Statement.**, **Uses.**, **Proof.**, in '
            'that order'
        ])
        self.assertEqual(
            self.problems(text.replace('**Uses.** none.',
                                       '**Uses.** Lemma 2.')),
            ['Lemma 1 uses Lemma 2, which does not come before it'])
        self.assertEqual(
            self.problems(text.replace('**Uses.** none.',
                                       '**Uses.** Algebra.')),
            ['Lemma 1 says under **Uses.** which lemmas it uses, or '
             '"none"'])


class StatesTest(InformalTestCase):
    """What an informal result is, from the results of its challenge."""

    def test_before_and_after_its_review(self):
        unchecked = self.write_informal('upper', '3/2')
        rejected = self.write_informal('upper',
                                       '4/3',
                                       status='rejected',
                                       **{
                                           **APPROVED, 'review_verdict':
                                               'REJECT'
                                       })
        standing = self.write_informal('lower', '5/4', **APPROVED)
        self.assertEqual(
            self.states(), {
                unchecked: (informal.UNCHECKED, ()),
                rejected: (informal.REJECTED, ()),
                standing: (informal.STANDING, ()),
            })

    def test_a_solution_of_the_other_side_contradicts_it(self):
        upper = self.write_informal('upper', '3/2', **APPROVED)
        lower = self.write_informal('lower', '5/4', **APPROVED)
        # A solution that no machine has checked yet says nothing.
        self.write_solution('lower', '2', status='candidate')
        self.assertEqual(self.states()[upper], (informal.STANDING, ()))
        against = self.write_solution('lower', '2')
        found = self.states()
        self.assertEqual(found[upper], (informal.CONTRADICTED, (against,)))
        # The same solution proves the informal lower bound, and more.
        self.assertEqual(found[lower], (informal.PROVED, (against,)))

    def test_a_strict_lower_bound_at_the_same_value_crosses(self):
        upper = self.write_informal('upper', '3/2', **APPROVED)
        against = self.write_solution('lower', '3/2')
        self.assertEqual(self.states()[upper],
                         (informal.CONTRADICTED, (against,)))

    def test_a_solution_of_its_side_proves_it_at_its_value_or_better(self):
        upper = self.write_informal('upper', '3/2', **APPROVED)
        self.write_solution('upper', '5/3')
        self.assertEqual(self.states()[upper], (informal.STANDING, ()))
        same = self.write_solution('upper', '3/2')
        self.assertEqual(self.states()[upper], (informal.PROVED, (same,)))
        better = self.write_solution('upper', '4/3')
        self.assertEqual(self.states()[upper],
                         (informal.PROVED, tuple(sorted([same, better]))))

    def test_a_rejected_solution_and_a_reduction_do_not_count(self):
        upper = self.write_informal('upper', '3/2', **APPROVED)
        self.write_solution('upper', '4/3', status='rejected')
        self.write_solution('lower', '2', status='rejected')
        self.assertEqual(self.states()[upper], (informal.STANDING, ()))

    def test_the_best_of_a_side_stands_and_the_others_are_superseded(self):
        first = self.write_informal('upper', '3/2', **APPROVED)
        second = self.write_informal('upper', '4/3', **APPROVED)
        low = self.write_informal('lower', '5/4', **APPROVED)
        lower = self.write_informal('lower', '6/5', **APPROVED)
        self.assertEqual(
            self.states(), {
                first: (informal.SUPERSEDED, (second,)),
                second: (informal.STANDING, ()),
                low: (informal.STANDING, ()),
                lower: (informal.SUPERSEDED, (low,)),
            })

    def test_two_sides_that_cross_are_in_conflict(self):
        upper = self.write_informal('upper', '3/2', **APPROVED)
        lower = self.write_informal('lower', '2', **APPROVED)
        weaker = self.write_informal('lower', '5/4', **APPROVED)
        self.assertEqual(
            self.states(), {
                upper: (informal.CONFLICT, (lower,)),
                lower: (informal.CONFLICT, (upper,)),
                weaker: (informal.SUPERSEDED, (lower,)),
            })

    def test_a_challenge_that_changed_makes_it_stale(self):
        name = self.write_informal('upper', '3/2', **APPROVED)
        path = self.root / 'results' / name / 'result.json'
        record = json.loads(path.read_text())
        changed = sorted(record[informal.KEY]['sealed'])[0]
        record[informal.KEY]['sealed'][changed] = 'a' * 64
        path.write_text(json.dumps(record))
        found = informal.states(self.root, ledger.load_all(self.root)[0])[name]
        self.assertEqual(found.name, informal.STALE)
        self.assertEqual(
            found.reasons,
            (f'the challenge {UNIT} changed since the result was written: '
             f'{changed}',))
        # A stale result is not proved, whatever the solutions say.
        self.write_solution('upper', '3/2')
        self.assertEqual(self.states()[name], (informal.STALE, ()))

    def test_a_challenge_that_is_not_sealed_or_calibrated_makes_it_stale(self):
        name = self.write_informal('upper', '3/2', **APPROVED)
        result = self.result(name)
        parsed, _ = informal.parse(result)
        with mock.patch.object(seal, 'uncalibrated', return_value='no record'):
            self.assertEqual(
                informal.stale_reasons(self.root, parsed),
                [f'the challenge {UNIT} is not calibrated: no record'])
        with mock.patch.object(seal, 'level', return_value=seal.DRAFT):
            self.assertEqual(
                informal.stale_reasons(self.root, parsed)[0],
                f'the challenge {UNIT} is not sealed or frozen')
        self.assertEqual(informal.stale_reasons(self.root, parsed), [])


# A challenge's Lean file that defines the published bound of each side.
BASELINES = ('def lowerBaseline : Rat := 7 / 5\n'
             'def upperBaseline : Rat := 3\n')


class BaselineTest(InformalTestCase):
    """The published bound of the other side that a value crosses."""

    def crossed(self, side: str, number: str | None, text: str = BASELINES):
        """The bound that a value of a side crosses, by a Lean file."""
        return informal.crossed_baseline(
            challenges.load(self.root, 'toy', QUESTION), text, side,
            value(number))

    def test_a_value_beyond_the_other_sides_bound_crosses_it(self):
        self.assertEqual(self.crossed('upper', '4/3'), '7/5 of the side lower')
        self.assertEqual(self.crossed('upper', '3/2'), '')
        self.assertEqual(self.crossed('lower', '7/2'), '3 of the side upper')
        self.assertEqual(self.crossed('lower', '5/2'), '')
        # The lower side is strict, so the same value cannot hold on both.
        self.assertEqual(self.crossed('upper', '7/5'), '7/5 of the side lower')
        self.assertEqual(self.crossed('lower', '3'), '3 of the side upper')

    def test_a_file_without_baselines_names_none(self):
        self.assertEqual(
            self.crossed('upper', '4/3', 'def lower (c : Rat) : Prop := True'),
            '')
        self.assertEqual(self.crossed('proves', None), '')


class LimitBaselineTest(BaselineTest):
    """A lower side in the limit: the same value on both sides can hold."""
    lower = 'RaisesLowerBoundInLimit'

    def test_a_value_beyond_the_other_sides_bound_crosses_it(self):
        self.assertEqual(self.crossed('upper', '4/3'), '7/5 of the side lower')
        self.assertEqual(self.crossed('upper', '7/5'), '')
        self.assertEqual(self.crossed('lower', '3'), '')


class LimitStatesTest(InformalTestCase):
    """A lower side in the limit: the same value on both sides can hold."""
    lower = 'RaisesLowerBoundInLimit'

    def test_the_same_value_on_both_sides_does_not_cross(self):
        upper = self.write_informal('upper', '3/2', **APPROVED)
        lower = self.write_informal('lower', '3/2', **APPROVED)
        self.write_solution('lower', '3/2')
        found = self.states()
        self.assertEqual(found[upper], (informal.STANDING, ()))
        self.assertEqual(found[lower][0], informal.PROVED)


class ConjectureStatesTest(InformalTestCase):
    """A conjecture: a proof and a refutation."""
    kind = 'conjecture'

    def test_a_conjecture_has_its_two_sides(self):
        name = self.write_informal('proof', None)
        self.assertEqual(name, 'worst_ratio_proof_informal')
        self.assertEqual(self.problems(name), [])
        record = json.loads(
            (self.root / 'results' / name / 'result.json').read_text())
        self.assertEqual(record['result_class'], 'property')
        self.assertIsNone(record[informal.KEY]['value'])
        self.assertIn('none: a conjecture has no baseline',
                      (self.root / 'results' / name / 'claim.md').read_text())
        refuted = self.write_informal('refutation', None)
        claim = (self.root / 'results' / refuted / 'claim.md').read_text()
        self.assertIn('`¬ LoopGT.Toy.Challenges.WorstRatio.stmt`', claim)
        wrong = self.write_informal(
            'upper', '3/2', **{
                informal.KEY: {
                    'challenge': UNIT,
                    'side': 'proof',
                    'value': '3/2',
                    'sealed': informal.digests(self.root, 'toy', QUESTION)
                }
            })
        self.assertIn('"informal_of.value" is null for a conjecture',
                      self.problems(wrong))

    def test_a_solution_settles_it_one_way_or_the_other(self):
        proof = self.write_informal('proof', None, **APPROVED)
        self.assertEqual(self.states()[proof], (informal.STANDING, ()))
        solved = self.write_solution('proof', None)
        self.assertEqual(self.states()[proof], (informal.PROVED, (solved,)))

    def test_a_refutation_in_lean_contradicts_an_informal_proof(self):
        proof = self.write_informal('proof', None, **APPROVED)
        against = self.write_solution('refutation', None)
        self.assertEqual(self.states()[proof],
                         (informal.CONTRADICTED, (against,)))

    def test_a_proof_and_a_refutation_are_in_conflict(self):
        proof = self.write_informal('proof', None, **APPROVED)
        refutation = self.write_informal('refutation', None, **APPROVED)
        self.assertEqual(
            self.states(), {
                proof: (informal.CONFLICT, (refutation,)),
                refutation: (informal.CONFLICT, (proof,)),
            })


class LevelsTest(InformalTestCase):
    """Who compared the specification, and who checked the proof."""

    def test_the_review_level_is_the_lower_of_setup_and_challenge(self):
        name = self.write_informal('upper', '3/2')
        parsed, _ = informal.parse(self.result(name))
        self.assertEqual(informal.review_level(self.root, parsed), seal.AGENT)
        for setup, challenge, expected in ((seal.HUMAN, seal.AGENT, seal.AGENT),
                                           (seal.AGENT, seal.HUMAN, seal.AGENT),
                                           (seal.HUMAN, seal.HUMAN, seal.HUMAN),
                                           (seal.HUMAN, seal.DRAFT,
                                            seal.DRAFT)):
            levels = {'toy': setup, UNIT: challenge}
            with mock.patch.object(
                    seal,
                    'level',
                    side_effect=lambda root, unit, found=levels: found[unit]):
                self.assertEqual(informal.review_level(self.root, parsed),
                                 expected)

    def test_who_checked_the_proof(self):
        name = self.write_informal('upper', '3/2')
        self.assertEqual(informal.checked_by(self.result(name)), '')
        name = self.write_informal('upper', '4/3', **APPROVED)
        self.assertEqual(informal.checked_by(self.result(name)), 'agents')
        name = self.write_informal('upper',
                                   '5/4',
                                   human_signoff='A. Person, 2026-12-09',
                                   **APPROVED)
        self.assertEqual(informal.checked_by(self.result(name)),
                         'agents; signed off by A. Person, 2026-12-09')


class ReportTest(InformalTestCase):
    """What the index and ``status`` show of informal results."""

    def test_the_index_shows_the_level_of_setup_and_challenge(self):
        name = self.write_informal('upper', '3/2', **APPROVED)
        results = ledger.load_all(self.root)[0]
        row = ledger.render_table(self.root, results).splitlines()[2]
        self.assertIn(name, row)
        self.assertIn(f'| {seal.AGENT} |', row)
        self.assertIn('| I |', row)
        self.assertIn('| candidate, standing |', row)
        with mock.patch.object(seal, 'uncalibrated', return_value='no record'):
            row = ledger.render_table(self.root, results).splitlines()[2]
        self.assertIn('| candidate, stale |', row)
        # The table escapes the underscore of the question's name.
        self.assertIn(
            '| stale: the challenge toy@worst\\_ratio is not calibrated: no '
            'record |', row)
        with mock.patch.object(
                seal,
                'stale',
                side_effect=lambda root, unit: ['Setup.lean changed'] *
            (unit == 'toy')):
            parsed, _ = informal.parse(self.result(name))
            self.assertEqual(informal.specification(self.root, parsed),
                             'stale: Setup.lean changed')

    def test_status_lists_them_and_counts_what_the_checks_missed(self):
        self.assertEqual(
            informal.report(self.root,
                            ledger.load_all(self.root)[0]), [])
        unchecked = self.write_informal('upper', '7/4')
        proved = self.write_informal('upper', '3/2', **APPROVED)
        wrong = self.write_informal('upper', '11/10', **APPROVED)
        same = self.write_solution('upper', '3/2')
        against = self.write_solution('lower', '5/4')
        lines = informal.report(self.root, ledger.load_all(self.root)[0])
        self.assertIn('that Lean did not check', lines[0])
        self.assertEqual(
            sorted(lines[1:-1]),
            sorted([
                f'  {unchecked}: unchecked; review level agent; proof checked '
                'by nobody yet',
                f'  {proved}: proved in Lean ({same}); review level agent; '
                'proof checked by agents',
                f'  {wrong}: contradicted ({against}); review level agent; '
                'proof checked by agents',
            ]))
        self.assertEqual(
            lines[-1],
            '  2 approved by the agents\' review; of these, 1 proved in Lean '
            'since and 1 contradicted by a solution since.')

    def test_a_contradicted_result_fails_nothing(self):
        wrong = self.write_informal('upper', '11/10', **APPROVED)
        against = self.write_solution('lower', '5/4')
        self.assertEqual(self.states()[wrong][0], informal.CONTRADICTED)
        self.assertEqual(self.problems(wrong), [])
        # The index says what has become of it, beside its status.
        table = ledger.render_table(self.root, ledger.load_all(self.root)[0])
        row = next(line for line in table.splitlines()
                   if line.startswith(f'| [{wrong}]'))
        self.assertIn(f'| candidate, contradicted ([{against}]({against}/)) |',
                      row)

    def test_the_index_adds_nothing_to_another_status(self):
        rejected = self.write_informal('upper', '4/3', status='rejected')
        unchecked = self.write_informal('upper', '3/2')
        solved = self.write_solution('lower', '5/4')
        table = ledger.render_table(self.root, ledger.load_all(self.root)[0])
        rows = {
            line.split('](')[0][3:]: line for line in table.splitlines()[2:]
        }
        self.assertIn('| rejected |', rows[rejected])
        self.assertIn('| candidate, unchecked |', rows[unchecked])
        self.assertIn('| verified |', rows[solved])


class SharedRulesTest(InformalTestCase):
    """What this module has in common with the ledger, a solution's records
    and the race between solutions."""

    def test_the_constants_of_the_ledger(self):
        self.assertEqual(informal.MAX_TITLE, ledger.MAX_TITLE)
        self.assertEqual(informal.CHECKED_STATUSES, ledger.CHECKED_STATUSES)
        self.assertLess(set(informal.STATUSES), set(ledger.STATUSES))
        self.assertIn(informal.TRUST_LEVEL, ledger.TRUST_LEVELS)

    def test_a_side_is_worded_as_a_solution_words_it(self):
        for side, number in (('lower', '2'), ('upper', '3/2')):
            solution = solutions.Solution(
                'toy', solutions.claim_name(QUESTION, side, value(number)),
                QUESTION, side, value(number))
            said = solution_records.record(self.root, solution, {})['claim']
            what = said.split(': ', 1)[1]
            self.assertIn(
                what,
                informal.record(self.root, 'toy', QUESTION, side,
                                value(number))['claim'] + '.')

    def test_a_long_value_leaves_the_title(self):
        long = '1' + '0' * 60 + '/7'
        record = informal.record(self.root, 'toy', QUESTION, 'upper',
                                 value(long))
        self.assertEqual(
            record['title'],
            'Q1: an upper bound below the published one, in natural language')
        self.assertIsNone(ledger.title_problem(record['title']))
        self.assertIn(long, record['claim'])

    def test_crossing_and_better_are_the_rules_of_the_race(self):
        challenge = challenges.load(self.root, 'toy', QUESTION)
        # pylint: disable=protected-access
        for lower, upper in (('1', '2'), ('2', '2'), ('3', '2'), ('3/2',
                                                                  '4/3')):
            best = {'lower': {'value': lower}, 'upper': {'value': upper}}
            self.assertEqual(
                informal._crosses(challenge, value(lower), value(upper)),
                bool(solve.crossing(challenge, best)), (lower, upper))
            for side in challenges.SIDES:
                self.assertEqual(
                    informal._better(side, value(lower), value(upper)),
                    solve.beats(side, lower, [upper]), (side, lower, upper))


if __name__ == '__main__':
    unittest.main()
