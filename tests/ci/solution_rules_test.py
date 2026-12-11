"""Tests for ci.gate.solution_rules, through ci.gate.review_gate."""

import fractions
import json
import unittest

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import frontier
from loopgt.records import lean_certificates
from loopgt.records import scaffold
from loopgt.records import solution_records
from ci.gate import review_gate
from ci.gate import solution_rules
from ci.lean import audit_gate
from tests import fake_repo
from tests.ci import lock_fixture

_CLAIM = 'worst_ratio_lower_17_over_12'
_STATEMENT = 'lean/LoopGT/Domains/Toy/Claims/WorstRatioLower17Over12.lean'
_PROOF = 'lean/LoopGT/Domains/Toy/Claims/WorstRatioLower17Over12/Proof.lean'
_RECORD = f'results/{_CLAIM}/result.json'
_THEOREM = 'LoopGT.Toy.WorstRatioLower17Over12.solution'


class _SolutionTestCase(fake_repo.TestCase):
    """A sealed challenge on main, and helpers to submit solutions."""

    def setUp(self):
        super().setUp()
        self._setup()
        lock_fixture.publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.base = self._head()

    def _setup(self) -> None:
        fake_repo.write_solvable(self.root)

    def _head(self) -> str:
        return fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def _commit(self, message: str = 'Solve') -> str:
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', message)
        return self._head()

    def _merge(self, side: str, value: str | None, status: str = 'candidate'):
        """Puts a solution on the base, as a merge would."""
        scaffold.new_solution(self.root, 'worst_ratio', side, value)
        if status != 'candidate':
            claim = f'worst_ratio_{side}' + ('' if value is None else '_' +
                                             value.replace('/', '_over_'))
            path = self.root / 'results' / claim / 'result.json'
            record = json.loads(path.read_text())
            record['status'] = status
            path.write_text(json.dumps(record))
        self.base = self._commit('Merge an earlier solution')

    def _check(self, strict: bool = True) -> list[str]:
        head = self._commit()
        return review_gate.check(self.root, self.base, head, strict).problems

    def _submit(self, side='lower', value='17/12', strict=True) -> list[str]:
        scaffold.new_solution(self.root, 'worst_ratio', side, value, 'agent',
                              'model')
        return self._check(strict)

    def _assert_problem(self, problems: list[str], text: str) -> None:
        self.assertTrue(any(text in problem for problem in problems), problems)


class SubmitTest(_SolutionTestCase):
    """A pull request that adds a solution."""

    def test_a_solution_as_written_passes(self):
        self.assertEqual(self._submit(), [])

    def test_also_under_the_owners_rules(self):
        self.assertEqual(self._submit(strict=False), [])

    def test_any_number_of_commits(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self._commit('Scaffold')
        proof = self.root / _PROOF
        proof.write_text(proof.read_text().replace('sorry', 'trivial'))
        self._commit('Prove')
        (self.root / 'x.txt').write_text('x')
        self._commit('Add')
        (self.root / 'x.txt').unlink()
        self.assertEqual(self._check(), [])

    def test_a_changed_statement_or_claim_fails(self):
        for path, change in (
            (_STATEMENT, lambda text: text.replace('(17 / 12)', '(17 / 13)')),
            (f'domains/toy/claims/{_CLAIM}.json', lambda text: text + '\n')):
            with self.subTest(path=path):
                scaffold.new_solution(self.root, 'worst_ratio', 'lower',
                                      '17/12')
                file = self.root / path
                file.write_text(change(file.read_text()))
                self._assert_problem(self._check(), f'{path} is not what')
                fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)

    def test_a_record_that_names_another_domain_fails(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        file = self.root / _RECORD
        record = json.loads(file.read_text())
        for domain in ('other', 'demo_nfg', None):
            with self.subTest(domain=domain):
                file.write_text(json.dumps({**record, 'domain': domain}))
                self._assert_problem(self._check(), f'{_RECORD} is not what')
                # Its theorem is still required of the audit.
                self.assertEqual(
                    solution_rules.solution_at(self.root, 'HEAD', _CLAIM)[0],
                    'toy')

    def test_changed_records_fail(self):
        for path, change in (
            (f'results/{_CLAIM}/claim.md', lambda text: text + 'More.\n'),
            (f'results/{_CLAIM}/summary.md', lambda text: 'Other.\n'),
            (_RECORD, lambda text: text.replace('"candidate"', '"verified"')),
            (_RECORD, lambda text: text.replace('"model"', '"version"')),
        ):
            with self.subTest(path=path):
                scaffold.new_solution(self.root, 'worst_ratio', 'lower',
                                      '17/12')
                file = self.root / path
                file.write_text(change(file.read_text()))
                self._assert_problem(self._check(), path)
                fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)

    def test_another_file_fails(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        for extra in ('docs/x.md', f'results/{_CLAIM}/review.md',
                      f'results/{_CLAIM}/sources.json'):
            (self.root / extra).parent.mkdir(parents=True, exist_ok=True)
            (self.root / extra).write_text('x\n')
        problems = self._check()
        for extra in ('docs/x.md', f'results/{_CLAIM}/review.md',
                      f'results/{_CLAIM}/sources.json'):
            self._assert_problem(
                problems, f'{extra}: a pull request that adds '
                'the solution')

    def test_a_symbolic_link_fails(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / _PROOF).parent.joinpath('Link.lean').symlink_to(self.root /
                                                                     _PROOF)
        self._assert_problem(self._check(), 'a symbolic link or a submodule')

    def test_a_missing_proof_fails(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / _PROOF).unlink()
        self._assert_problem(self._check(), 'Proof.lean is missing')

    def test_a_draft_challenge_fails(self):
        seal.unseal(self.root, 'toy@worst_ratio')
        self.base = self._commit('Unseal')
        solution = solutions.Solution('toy', _CLAIM, 'worst_ratio', 'lower',
                                      fractions.Fraction(17, 12))
        files = solution_records.texts(self.root, solution, {
            'agent': '',
            'model': ''
        })
        files[_PROOF] = solution_records.proof_text(
            domains.load(self.root, 'toy'), solution)
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self._assert_problem(self._check(), 'the challenge toy@worst_ratio is '
                             'a draft')

    def test_an_uncalibrated_challenge_fails(self):
        # The calibration of its challenge is revoked: no record of it is in
        # force.
        (key, _), = attestations.records(freeze.read_lock(self.root),
                                         'toy@worst_ratio',
                                         attestations.CALIBRATION)
        with fake_repo.at('2026-12-02T00:00:00+00:00'):
            seal.revoke(self.root, key, 'A target tests the wrong side.')
        self.base = self._commit('Revoke the calibration')
        self._assert_problem(
            self._submit(), 'the challenge toy@worst_ratio is not calibrated, '
            'so no solution of it counts: no calibration of toy@worst_ratio '
            'is in force')

    def test_a_stale_challenge_fails(self):
        # The Setup that the challenge imports changed after its seal.
        lean = self.root / 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
        lean.write_text('module\n\npublic import LoopGT.Domains.Toy.Setup\n\n' +
                        lean.read_text())
        self.base = self._commit('The challenge imports the Setup')
        # Reseal it on the Setup as it is, then change the Setup.
        seal.unseal(self.root, 'toy@worst_ratio')
        run_id = fake_repo.review(self.root, 'toy@worst_ratio').run_id
        seal.seal(self.root,
                  'toy@worst_ratio',
                  run_id,
                  runner=fake_repo.lean_from_proved_file)
        seal.unseal(self.root, 'toy')
        setup = self.root / 'lean/LoopGT/Domains/Toy/Setup.lean'
        setup.write_text('def setup := 2\n')
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        self.assertIn('Setup.lean, which it imports, changed after its seal',
                      ' '.join(seal.stale(self.root, 'toy@worst_ratio')))
        self.base = self._commit('Change the Setup')
        self._assert_problem(
            self._submit(), 'the challenge toy@worst_ratio is not calibrated, '
            'so no solution of it counts: toy@worst_ratio is stale')

    def test_two_solutions_or_a_solution_and_a_claim_fail(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '2')
        self._assert_problem(self._check(), 'adds one solution')
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        fake_repo.write_claim(self.root)
        (self.root / 'results/better_bound').mkdir(parents=True)
        (self.root / 'results/better_bound/claim.md').write_text('A claim.\n')
        self._assert_problem(self._check(), 'touches no other result')


class RaceTest(_SolutionTestCase):
    """A solution beats the base and does not contradict it."""

    def test_a_lower_bound_must_beat_the_base(self):
        self._merge('lower', '2')
        self._assert_problem(self._submit('lower', '17/12'), 'does not beat 2')
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self.assertEqual(self._submit('lower', '3'), [])

    def test_an_upper_bound_must_beat_the_base(self):
        self._merge('upper', '2')
        self._assert_problem(self._submit('upper', '5/2'), 'does not beat 2')
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self.assertEqual(self._submit('upper', '17/12'), [])

    def test_a_rejected_solution_does_not_count(self):
        self._merge('lower', '2', status='rejected')
        self.assertEqual(self._submit('lower', '17/12'), [])

    def test_bounds_that_cross_flag_the_challenge(self):
        self._merge('upper', '3/2')
        self.assertEqual(self._submit('lower', '17/12'), [])
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        for value in ('2', '3/2'):
            with self.subTest(value=value):
                self._assert_problem(self._submit('lower', value),
                                     'the challenge itself is wrong')
                fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)


class InLimitTest(_SolutionTestCase):
    """A lower bound reached in the limit may meet the upper bound."""

    def _setup(self) -> None:
        fake_repo.write_solvable(self.root, lower='RaisesLowerBoundInLimit')

    def test_equal_bounds_are_consistent(self):
        self._merge('upper', '3/2')
        self.assertEqual(self._submit('lower', '3/2'), [])
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self._assert_problem(self._submit('lower', '2'),
                             'the challenge itself is wrong')


class ConjectureTest(_SolutionTestCase):
    """A conjecture is settled once."""

    def _setup(self) -> None:
        fake_repo.write_solvable(self.root, kind='conjecture')

    def test_settled_once(self):
        self.assertEqual(self._submit('proof', None), [])
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self._merge('proof', None)
        self._assert_problem(self._submit('refutation', None),
                             'already settled by worst_ratio_proof')


class _SealedTestCase(_SolutionTestCase):
    """A merged solution that the audit proves, and its seal."""

    def setUp(self):
        super().setUp()
        self._merge('lower', '17/12')
        (self.root / fake_repo.PROVED_FILE).write_text(f'{_THEOREM}\n')
        self.base = self._commit('Prove')

    def _seal(self) -> None:
        seal.seal_derived(self.root,
                          f'toy:{_CLAIM}',
                          runner=fake_repo.lean_from_proved_file)
        path = self.root / _RECORD
        record = json.loads(path.read_text())
        record['status'] = 'verified'
        path.write_text(json.dumps(record, indent=2) + '\n')


class SealedSolutionTest(_SealedTestCase):
    """After the merge, only the status of a solution changes."""

    def test_the_owners_seal_passes(self):
        self._seal()
        self.assertEqual(self._check(strict=False), [])

    def test_the_strict_rules_change_no_solution_of_the_base(self):
        self._seal()
        self._assert_problem(self._check(strict=True),
                             'does not change a solution that the base has')

    def test_only_the_status_changes(self):
        self._seal()
        path = self.root / _RECORD
        record = json.loads(path.read_text())
        record['claim'] = 'Something else.'
        path.write_text(json.dumps(record))
        proof = self.root / _PROOF
        proof.write_text(proof.read_text() + '-- more\n')
        problems = self._check(strict=False)
        self._assert_problem(
            problems, 'nothing of a solution of the base but '
            'its status')
        self._assert_problem(
            problems, f'{_PROOF}: a pull request may change '
            'only the status')

    def test_a_solution_answers_only_a_question_it_settles(self):
        self._seal()
        path = self.root / 'domains/toy/questions.json'
        register = json.loads(path.read_text())
        register['worst_ratio'].update(status='answered', answered_by=_CLAIM)
        path.write_text(json.dumps(register, indent=2) + '\n')
        # Its lower side is strict, and no upper bound is sealed.
        self._assert_problem(
            self._check(strict=False),
            f'answered by the solution {_CLAIM}, which does '
            'not close the gap')

    def test_a_derived_seal_of_another_value_fails(self):
        self._seal()
        seals = json.loads((self.root / 'sealed.lock').read_text())
        seals['units'][f'toy:{_CLAIM}']['derived']['value'] = '2'
        (self.root / 'sealed.lock').write_text(json.dumps(seals))
        self._assert_problem(self._check(strict=False),
                             'records another challenge, side or value')

    def test_a_derived_seal_with_a_hypothesis_fails(self):
        self._seal()
        seals = json.loads((self.root / 'sealed.lock').read_text())
        seals['units'][f'toy:{_CLAIM}']['derived']['assuming'] = 'other'
        (self.root / 'sealed.lock').write_text(json.dumps(seals))
        self._assert_problem(self._check(strict=False),
                             'records another hypothesis')

    def test_the_seal_changes_no_challenge(self):
        self._seal()
        fake_repo.write_challenge(self.root,
                                  question='other_one',
                                  record=fake_repo.challenge_record(
                                      'other_one', kind='conjecture'))
        self._assert_problem(self._check(strict=False),
                             'must not change a challenge')


class RetirementTest(_SealedTestCase):
    """The seal of a solution that settles its question retires it: an upper
    bound sealed on the base meets the lower bound it seals."""

    _REGISTER = 'domains/toy/questions.json'
    _FRONTIER = 'domains/toy/frontier.md'
    _UPPER = 'worst_ratio_upper_17_over_12'

    def _setup(self) -> None:
        fake_repo.write_solvable(self.root, lower='RaisesLowerBoundInLimit')

    def setUp(self):
        super().setUp()
        scaffold.new_solution(self.root, 'worst_ratio', 'upper', '17/12')
        with (self.root / fake_repo.PROVED_FILE).open('a') as file:
            file.write('LoopGT.Toy.WorstRatioUpper17Over12.solution\n')
        seal.seal_derived(self.root,
                          f'toy:{self._UPPER}',
                          runner=fake_repo.lean_from_proved_file)
        fake_repo.write_question(self.root, question='other', number=2)
        parts = {label: 'Some text.' for label in frontier.PARTS}
        text = ''
        for question in ('worst_ratio', 'other'):
            text = frontier.with_question(text, f'The question {question}', {
                **parts, 'Id': f'`{question}`'
            }, 'Open questions on `toy`')
        (self.root / self._FRONTIER).write_text(text)
        self.text = text
        self.base = self._commit('A survey')

    def _retire(self,
                *answered: tuple[str, str],
                kept: tuple[str, ...] = (),
                sealing: bool = True):
        """Seals the solution, unless told otherwise, and retires questions
        as answered by results; takes their sections out of the list, but
        for those kept."""
        if sealing:
            self._seal()
        path = self.root / self._REGISTER
        register = json.loads(path.read_text())
        for question, result in answered:
            register[question].update(status='answered', answered_by=result)
        path.write_text(json.dumps(register, indent=2) + '\n')
        (self.root / self._FRONTIER).write_text(
            frontier.without_questions(
                self.text, [q for q, _ in answered if q not in kept]))

    def test_the_seal_retires_the_question_it_settles(self):
        self._retire(('worst_ratio', _CLAIM))
        self.assertEqual(self._check(strict=False), [])

    def test_a_question_settled_earlier_is_retired_alone(self):
        self._seal()
        self.base = self._commit('Seal')
        self._retire(('worst_ratio', _CLAIM), sealing=False)
        self.assertEqual(self._check(strict=False), [])
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        # The base's upper bound closes the gap too.
        self._retire(('worst_ratio', self._UPPER), sealing=False)
        self.assertEqual(self._check(strict=False), [])
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self._retire(('other', _CLAIM), sealing=False)
        self._assert_problem(self._check(strict=False),
                             'which does not close the gap')

    def test_it_retires_no_question_otherwise(self):
        for name, answered, kept, file in (
            ('by another result', [('worst_ratio', 'another')], (),
             self._REGISTER),
            ('another question', [('other', _CLAIM)], (), self._REGISTER),
            ('with its section kept', [('worst_ratio', _CLAIM)],
             ('worst_ratio',), self._FRONTIER),
        ):
            with self.subTest(change=name):
                self._retire(*answered, kept=kept)
                problems = self._check(strict=False)
                fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
                self._assert_problem(problems, f'{file}: seals ')
        self._retire(('worst_ratio', _CLAIM))
        (self.root / self._FRONTIER).write_text(
            frontier.without_questions(self.text, ['worst_ratio', 'other']))
        self._assert_problem(self._check(strict=False),
                             f'{self._FRONTIER}: seals ')
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self._retire(('worst_ratio', _CLAIM))
        self._assert_problem(self._check(strict=True),
                             'must not change a domain\'s open questions')


class AuditGateTest(_SolutionTestCase):
    """The audit gate requires a touched solution to be proved."""

    def test_a_touched_solution_must_be_proved(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        head = self._commit()
        required = audit_gate.solutions_touched(self.root, self.base, head)
        self.assertEqual(required, {'toy': {_THEOREM}})
        self.assertEqual(
            audit_gate.compare({'toy': {
                _THEOREM: 'proved'
            }}, {}, required), [])
        self.assertEqual(
            audit_gate.compare({'toy': {
                _THEOREM: 'sorry'
            }}, {}, required), [
                f'toy: {_THEOREM}: a solution is proved when it is '
                'submitted, but it is sorry'
            ])
        self.assertIn('not audited', audit_gate.compare({}, {}, required)[0])

    def test_the_calibration_of_its_challenge_must_be_proved(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        head = self._commit()
        theorems = [
            target.theorem for target in challenges.load(
                self.root, 'toy', 'worst_ratio').calibration
        ]
        self.assertEqual(len(theorems), 4)
        words = ('the solution worst_ratio_lower_17_over_12 counts only if '
                 'toy@worst_ratio is calibrated')
        checked = audit_gate.calibrations_touched(self.root, self.base, head)
        self.assertEqual(checked, {'toy': dict.fromkeys(theorems, words)})
        statuses = {'toy': dict.fromkeys(theorems, 'proved')}
        self.assertEqual(audit_gate.compare(statuses, {}, {}, checked), [])
        statuses['toy'][theorems[1]] = 'sorry'
        self.assertEqual(
            audit_gate.compare(statuses, {}, {}, checked),
            [f'toy: {theorems[1]}: {words}, but its theorem is sorry'])

    def test_an_ordinary_claim_may_stay_open(self):
        fake_repo.write_claim(self.root)
        (self.root / 'results/better_bound').mkdir(parents=True)
        (self.root / 'results/better_bound/result.json').write_text(
            json.dumps({'domain': 'toy'}))
        head = self._commit()
        self.assertEqual(
            audit_gate.solutions_touched(self.root, self.base, head), {})


class MigratedAuditGateTest(_SolutionTestCase):
    """The targets of a challenge that a record of origin ``migrate``
    calibrates, as the one migration of the seals left it."""

    def _setup(self) -> None:
        fake_repo.write_solvable(self.root, migrated=True)

    def test_its_calibration_must_be_proved_all_the_same(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        head = self._commit()
        theorems = [
            target.theorem for target in challenges.load(
                self.root, 'toy', 'worst_ratio').calibration
        ]
        self.assertEqual(len(theorems), 4)
        words = ('the solution worst_ratio_lower_17_over_12 counts only if '
                 'toy@worst_ratio is calibrated')
        self.assertEqual(
            audit_gate.calibrations_touched(self.root, self.base, head),
            {'toy': dict.fromkeys(theorems, words)})


class CertificateSolutionTest(_SolutionTestCase):
    """A solution that gives a certificate, checked without its checker."""

    _CERTIFICATE = f'results/{_CLAIM}/certificate.json'

    def _setup(self) -> None:
        fake_repo.write_solvable(self.root, certified=True)

    def _new(self) -> None:
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              certificate=True)
        (self.root / self._CERTIFICATE).write_text(
            json.dumps(fake_repo.certificate('17/12', '2')))

    def test_a_certificate_solution_passes(self):
        self._new()
        self.assertEqual(self._check(), [])
        head = self._head()
        self.assertEqual(
            audit_gate.solutions_touched(self.root, self.base, head), {})

    def test_its_certificate_names_the_type_and_the_value(self):
        self._new()
        certificate = fake_repo.certificate('2', '3', kind='other')
        (self.root / self._CERTIFICATE).write_text(json.dumps(certificate))
        problems = self._check()
        self._assert_problem(problems, 'its type is not big_instance')
        self._assert_problem(problems, 'its data.value is not "17/12"')

    def test_a_missing_certificate_fails(self):
        self._new()
        (self.root / self._CERTIFICATE).unlink()
        self._assert_problem(self._check(), 'unreadable')

    def test_a_proof_folder_is_another_file(self):
        self._new()
        (self.root / _PROOF).parent.mkdir(parents=True)
        (self.root / _PROOF).write_text('-- a proof\n')
        self._assert_problem(
            self._check(), f'{_PROOF}: a pull request that '
            'adds the solution')

    def test_a_fixture_cannot_pass_for_its_certificate(self):
        self._new()
        path = self.root / _RECORD
        record = json.loads(path.read_text())
        record['certificates'] = ['domains/toy/fixtures/valid/one.json']
        path.write_text(json.dumps(record, indent=2) + '\n')
        self._assert_problem(self._check(), f'{_RECORD} is not what')


class LeanCertificateSolutionTest(_SolutionTestCase):
    """A proof written from the data of a certificate checked in Lean: a
    proof like any other, whose data is what it proves."""

    _DATA = f'results/{_CLAIM}/lean_certificate.json'

    def _setup(self) -> None:
        fake_repo.write_solvable(self.root)
        fake_repo.write_certificate_module(self.root)

    def _new(self, data: object) -> None:
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              certificate=True)
        path = self.root / self._DATA
        path.write_text(
            json.dumps({
                **json.loads(path.read_text()), 'data': data
            }))
        lean_certificates.write_proof(self.root, _CLAIM)

    def test_a_proof_written_from_its_data_passes(self):
        self._new({'xs': ['1/2', '3'], 'size': 2})
        self.assertEqual(self._check(), [])
        # CI audits its theorem, as any proof's.
        self.assertEqual(
            audit_gate.solutions_touched(self.root, self.base, self._head()),
            {'toy': {_THEOREM}})

    def test_a_proof_that_its_data_does_not_give_fails(self):
        self._new({'xs': ['1/2'], 'size': 1})
        proof = self.root / _PROOF
        proof.write_text(proof.read_text().replace('(1/2 : Rat)', '1'))
        self._assert_problem(
            self._check(), f'{_PROOF} is not what `python -m loopgt '
            f'certificate-proof {_CLAIM}` writes from {self._DATA}')

    def test_data_that_is_no_data_fails(self):
        self._new({'xs': [], 'size': 0})
        path = self.root / self._DATA
        path.write_text(path.read_text().replace('[]', '["sorry"]'))
        self._assert_problem(self._check(), '"sorry" is not a rational')

    def test_data_of_a_direction_without_a_module_fails(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'upper', '1')
        path = self.root / 'results/worst_ratio_upper_1/lean_certificate.json'
        path.write_text(
            json.dumps({
                'challenge': 'toy@worst_ratio',
                'side': 'upper',
                'value': '1',
                'data': 1
            }))
        self._assert_problem(
            self._check(), 'toy@worst_ratio has no certificate module of the '
            'direction upper')


_REDUCTION = 'worst_ratio_lower_17_over_12_assuming_big_conjecture'
_HYPOTHESIS_JSON = 'domains/toy/challenges/big_conjecture.json'
_HYPOTHESIS_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/BigConjecture.lean'


class ReductionTest(_SolutionTestCase):
    """A reduction, with or without its new hypothesis."""

    def _reduce(self, side='lower', value='17/12', assuming='big_conjecture'):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              side,
                              value,
                              assuming=assuming)
        return self._check()

    def test_a_reduction_and_its_new_hypothesis_pass(self):
        self.assertEqual(self._reduce(), [])

    def test_the_hypothesis_is_new_and_unregistered(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        fake_repo.write_question(self.root, question='big_conjecture', number=2)
        fake_repo.git(self.root, 'add', 'domains/toy/questions.json')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Register')
        self.base = self._head()
        self._assert_problem(self._check(), '"big_conjecture" is a question of '
                             'a register')

    def test_the_hypothesis_is_a_conjecture(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        fake_repo.write_challenge(
            self.root,
            question='big_conjecture',
            record=fake_repo.challenge_record('big_conjecture'))
        self._assert_problem(
            self._check(), 'toy@big_conjecture: a reduction assumes a '
            'conjecture')

    def test_a_hypothesis_without_its_namespace_fails(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        lean = self.root / _HYPOTHESIS_LEAN
        text = lean.read_text()
        opening = 'namespace LoopGT.Toy.Challenges.BigConjecture\n'
        # Gone, or in a line comment, which Lean runs past a carriage return
        # that stands alone.
        for changed in ('', f'-- \r{opening}'):
            with self.subTest(changed=changed):
                lean.write_text(text.replace(opening, changed))
                self._assert_problem(
                    self._check(), 'its definitions are in the '
                    'namespace LoopGT.Toy.Challenges.BigConjecture')

    def test_another_challenge_file_fails(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        fake_repo.write_challenge(self.root,
                                  question='other_one',
                                  record=fake_repo.challenge_record(
                                      'other_one', kind='conjecture'))
        self._assert_problem(
            self._check(), 'domains/toy/challenges/'
            'other_one.json: a pull request that adds')

    def test_an_existing_hypothesis_is_left_alone(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '3/2',
                              assuming='big_conjecture')
        self.base = self._commit('An earlier reduction')
        self.assertEqual(self._reduce('lower', '2'), [])
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        lean = self.root / _HYPOTHESIS_LEAN
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '2',
                              assuming='big_conjecture')
        lean.write_text(lean.read_text() + '-- changed\n')
        self._assert_problem(self._check(), f'{_HYPOTHESIS_LEAN}: a pull '
                             'request that adds')

    def test_a_reduction_beats_the_unconditional_bound(self):
        self._merge('lower', '2')
        self._assert_problem(self._reduce('lower', '17/12'), 'does not beat 2')
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self.assertEqual(self._reduce('lower', '3'), [])

    def test_a_reduction_beats_reductions_of_its_hypothesis_only(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '3',
                              assuming='big_conjecture')
        self.base = self._commit('A reduction')
        self._assert_problem(self._reduce('lower', '2'), 'does not beat 3')
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self.assertEqual(self._reduce('lower', '2', 'other_conjecture'), [])
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self.assertEqual(self._submit('lower', '2'), [])

    def test_a_reduction_is_not_checked_against_the_other_side(self):
        self._merge('upper', '3/2')
        self.assertEqual(self._reduce('lower', '2'), [])

    def test_the_owners_rules_take_the_hypothesis_too(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        self.assertEqual(self._check(strict=False), [])

    def test_its_seal_records_the_hypothesis_sealed(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        (self.root / fake_repo.PROVED_FILE).write_text(
            'LoopGT.Toy.WorstRatioLower17Over12AssumingBigConjecture.'
            'solution\n')
        # The owner's pipeline calibrates the hypothesis, then seals it.
        fake_repo.write_challenge(self.root,
                                  question='big_conjecture',
                                  record=fake_repo.challenge_record(
                                      'big_conjecture', kind='conjecture'))
        seal.seal(self.root,
                  'toy@big_conjecture',
                  fake_repo.review(self.root, 'toy@big_conjecture').run_id,
                  runner=fake_repo.lean_from_proved_file)
        lock_fixture.publish_runs(self.root)
        self.base = self._commit('Merge the reduction and seal its hypothesis')
        seal.seal_derived(self.root,
                          f'toy:{_REDUCTION}',
                          runner=fake_repo.lean_from_proved_file)
        path = self.root / 'results' / _REDUCTION / 'result.json'
        record = json.loads(path.read_text())
        record['status'] = 'verified'
        path.write_text(json.dumps(record, indent=2) + '\n')
        self.assertEqual(self._check(strict=False), [])


if __name__ == '__main__':
    unittest.main()
