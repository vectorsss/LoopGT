"""Tests for ci.gate.review_gate."""

import contextlib
import io
import json
import unittest
from unittest import mock

from loopgt.core import freeze
from loopgt.core import seal
from loopgt.records import frontier
from loopgt.records import questions
from ci.gate import maintainers
from ci.gate import review_gate
from tests import fake_repo
from tests import git_fixture
from tests.ci import lock_fixture
from tests.records import frontier_test

_CLAIM_JSON = 'domains/toy/claims/better_bound.json'
_CLAIM_LEAN = 'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean'
_CLAIM_PROOF = 'lean/LoopGT/Domains/Toy/Claims/BetterBound/Proof.lean'
_NAMESPACE = 'LoopGT.Toy.BetterBound'
_PROOFS = 'lean/LoopGT/Domains/Toy/Proofs.lean'
_RESULT = 'results/better_bound'
_REVIEW = f'{_RESULT}/review.md'
_RECORD = f'{_RESULT}/result.json'
_REVIEWER_RUN = '20261119T000000Z-reviewer-fake-ab12'
_FRONTIER = 'domains/toy/frontier.md'
_REGISTER = 'domains/toy/questions.json'
# The register of frontier_test.GOOD.
_NUMBERED = {
    question_id: {
        'number': number,
        'title': title,
        'listed': '2026-11-24',
        'status': 'open'
    } for number, (title,
                  question_id) in enumerate(frontier.ids(frontier_test.GOOD), 1)
}


def _record(**fields) -> str:
    record = {
        'id': 'better_bound',
        'domain': 'toy',
        'result_class': 'bound',
        'claim': 'A better bound.',
        'trust_level': 'L1',
        'status': 'candidate',
        'lean_theorem': 'LoopGT.Toy.betterBound',
        'review_verdict': None,
        'human_signoff': None,
    }
    record.update(fields)
    return json.dumps(record, indent=2) + '\n'


def _research(**fields) -> dict[str, str]:
    return {
        _CLAIM_JSON:
            json.dumps({
                'theorem': f'{_NAMESPACE}.betterBound',
                'statement': f'{_NAMESPACE}.Stmt_betterBound'
            }) + '\n',
        _CLAIM_LEAN:
            'def Stmt_betterBound : Prop := True\n',
        _CLAIM_PROOF:
            'theorem betterBound : Stmt_betterBound := trivial\n',
        f'{_RESULT}/claim.md':
            'The claim.\n',
        _RECORD:
            _record(**fields),
    }


def _review(verdict: str = 'APPROVE',
            grade: str = 'SUBSTANTIVE') -> dict[str, str]:
    significance = f'SIGNIFICANCE: {grade}\n' if grade else ''
    return {
        f'{_RESULT}/review_literature.md': 'Searched.\n',
        _REVIEW: f'Checked.\n\n{significance}VERDICT: {verdict}\n',
    }


def _reviewed(verdict: str = 'APPROVE',
              grade: str = 'SUBSTANTIVE',
              **fields) -> dict[str, str]:
    """A review commit: the review and the record's bookkeeping fields."""
    return {
        **_review(verdict, grade), _RECORD:
            _record(review_verdict=verdict, review_significance=grade, **fields)
    }


class _GateTestCase(git_fixture.GitTestCase):
    """A pull request on top of a base with one domain and no results."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            'domains/toy/domain.json':
                json.dumps({
                    'name': 'toy',
                    'title': 'Toy',
                    'lean_module': 'LoopGT.Domains.Toy',
                    'result_classes': ['bound'],
                    'targets': [],
                }),
            'lean/LoopGT/Domains/Toy/Proofs.lean':
                '',
            'results/.gitkeep':
                '',
        })

    def _check(self, strict: bool = False) -> review_gate.Report:
        return review_gate.check(self.root, self.base, 'HEAD', strict)

    def _assert_problem(self, report: review_gate.Report, text: str) -> None:
        self.assertTrue(any(text in problem for problem in report.problems),
                        report.problems)


class ReviewGateTest(_GateTestCase):
    """Rules for every pull request that touches results."""

    def test_pull_request_without_results_passes(self):
        self.commit({'lean/LoopGT/Domains/Toy/Proofs.lean': 'x'})
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertIn('This pull request touches no result.', report.notes)

    def test_result_without_review_fails(self):
        self.commit(_research())
        self._assert_problem(self._check(), f'{_REVIEW} is missing')

    def test_review_in_a_later_commit_passes(self):
        self.commit(_research())
        self.commit(_review())
        self.assertEqual(self._check().problems, [])

    def test_review_in_the_same_commit_fails(self):
        self.commit({**_research(), **_review()})
        self._assert_problem(self._check(), 'must be changed in a later commit')

    def test_change_after_the_review_fails(self):
        self.commit(_research())
        self.commit(_review())
        self.commit({_CLAIM_LEAN: 'def Stmt_betterBound : Prop := False\n'})
        self._assert_problem(self._check(), f'({_CLAIM_LEAN} in commit')

    def test_bookkeeping_after_the_review_passes(self):
        self.commit(_research(status='verified'))
        self.commit(_review())
        self.commit({
            _RECORD:
                _record(status='approved',
                        review_verdict='APPROVE',
                        review_significance='SUBSTANTIVE'),
            f'{_RESULT}/summary.md':
                'Summary.\n',
        })
        self.assertEqual(self._check().problems, [])

    def test_other_record_fields_after_the_review_fail(self):
        self.commit(_research())
        self.commit(_review())
        self.commit({_RECORD: _record(claim='A different claim.')})
        self._assert_problem(self._check(), f'({_RECORD} in commit')

    def test_missing_verdict_line_fails(self):
        self.commit(_research())
        self.commit({_REVIEW: 'VERDICT: APPROVE\n\nAn afterthought.\n'})
        self._assert_problem(self._check(), 'no verdict line')

    def test_review_without_a_significance_line_fails(self):
        for text in ('Checked.\n\nVERDICT: APPROVE\n',
                     'SIGNIFICANCE: KNOWN\n\nMore.\n\nVERDICT: APPROVE\n',
                     'Checked.\nSIGNIFICANCE: GREAT\nVERDICT: APPROVE\n'):
            with self.subTest(text=text):
                self.base = self.commit({})
                self.commit(_research())
                self.commit({_REVIEW: text})
                report = self._check()
                self._assert_problem(report, 'must end with the two lines')
                self._assert_problem(report, 'earlier rubric')

    def test_approved_status_needs_an_approving_review(self):
        for status in ('verified', 'approved', 'accepted'):
            with self.subTest(status=status):
                self.base = self.commit({})
                self.commit(_research(status=status))
                self.commit(_review('REVISE'))
                self._assert_problem(self._check(),
                                     f'status "{status}" needs "VERDICT')

    def test_approved_status_needs_a_substantive_grade(self):
        self.commit(_research())
        self.commit(_reviewed('APPROVE', 'INCREMENTAL', status='approved'))
        self._assert_problem(self._check(), 'needs "SIGNIFICANCE: SUBSTANTIVE"')

    def test_verified_status_takes_any_grade(self):
        for grade in ('SUBSTANTIVE', 'INCREMENTAL', 'KNOWN'):
            with self.subTest(grade=grade):
                self.base = self.commit({})
                self.commit(_research())
                self.commit(_reviewed('APPROVE', grade, status='verified'))
                self.assertEqual(self._check().problems, [])

    def test_recorded_verdict_must_match_the_review(self):
        self.commit(_research(review_verdict='APPROVE'))
        self.commit(_review('REJECT'))
        self._assert_problem(self._check(), 'says review_verdict "APPROVE"')

    def test_recorded_grade_must_match_the_review(self):
        for fields in ({
                'review_verdict': 'APPROVE'
        }, {
                'review_verdict': 'APPROVE',
                'review_significance': 'SUBSTANTIVE'
        }, {
                'review_significance': 'SUBSTANTIVE'
        }):
            with self.subTest(fields=fields):
                self.base = self.commit({})
                self.commit(_research())
                self.commit({
                    **_review('APPROVE', 'KNOWN'), _RECORD: _record(**fields)
                })
                self._assert_problem(
                    self._check(), 'but results/better_bound/review.md '
                    'says "KNOWN"')

    def test_claim_files_map_to_the_result(self):
        self.commit({_CLAIM_LEAN: 'def Stmt_betterBound : Prop := True\n'})
        report = self._check()
        self._assert_problem(report, f'better_bound: {_REVIEW} is missing')
        self.assertTrue(
            all(
                problem.startswith('better_bound: ')
                for problem in report.problems), report.problems)

    def test_proof_folder_belongs_to_the_result_but_is_not_reviewed(self):
        claim_lean = {_CLAIM_LEAN: 'better_bound'}
        for path in (_CLAIM_PROOF, f'{_CLAIM_LEAN[:-5]}/Lemmas/Step.lean'):
            self.assertEqual(review_gate.result_of(path, claim_lean),
                             'better_bound')
            self.assertEqual(review_gate.result_of(path, {}), 'better_bound')
        self.assertIsNone(review_gate.claim_of_lean(_PROOFS, claim_lean))
        self.commit(_research())
        self.commit(_review())
        self.commit({_CLAIM_PROOF: 'theorem betterBound := by simp\n'})
        self.assertEqual(self._check().problems, [])

    def test_merge_commit_fails(self):
        self.git('switch', '-q', '-c', 'side')
        self.commit({'side.txt': 'x'})
        self.git('switch', '-q', 'main')
        self.commit(_research())
        self.git('merge', '-q', '--no-edit', 'side')
        self.commit(_review())
        self._assert_problem(self._check(), 'linear history')

    def test_deleted_result_is_noted(self):
        self.base = self.commit({**_research(), **_review()})
        self.git('rm', '-q', '-r', _RESULT, _CLAIM_JSON, _CLAIM_LEAN)
        self.commit({})
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertIn('better_bound: deleted by this pull request',
                      report.notes)


class OpenQuestionsTest(_GateTestCase):
    """A domain's open questions change only in a pull request of their own."""

    def test_claim_that_changes_the_open_questions_fails(self):
        self.commit({**_research(), _FRONTIER: 'Another baseline.\n'})
        self.commit(_reviewed())
        for strict in (False, True):
            report = self._check(strict)
            self.assertEqual(len(report.problems), 1, report.problems)
            self._assert_problem(
                report, f'{_FRONTIER}: a pull request that '
                'touches a result must not change')

    def test_claim_that_deletes_the_open_questions_fails(self):
        self.base = self.commit({_FRONTIER: 'Open.\n'})
        self.commit({**_research(), _FRONTIER: None})
        self.commit(_reviewed())
        self._assert_problem(self._check(), _FRONTIER)

    def test_claim_that_changes_the_review_of_the_questions_fails(self):
        review = 'domains/toy/frontier_review_agent.md'
        self.commit({**_research(), review: 'Review.\n'})
        self.commit(_reviewed())
        self._assert_problem(
            self._check(True), f'{review}: a pull request that touches a '
            'result must not change')

    def test_claim_that_changes_the_register_fails(self):
        self.commit({**_research(), _REGISTER: '{}\n'})
        self.commit(_reviewed())
        self._assert_problem(
            self._check(True), f'{_REGISTER}: a pull request that touches a '
            'result must not change')

    def test_survey_that_numbers_its_questions_passes(self):
        self.commit({
            _FRONTIER: frontier_test.GOOD,
            _REGISTER: questions.dump(_NUMBERED)
        })
        for strict in (False, True):
            self.assertEqual(self._check(strict).problems, [])

    def test_every_question_of_the_list_is_registered(self):
        self.commit({_FRONTIER: frontier_test.GOOD})
        self._assert_problem(
            self._check(),
            f'{_REGISTER}: question "the_gap" is not in the register')

    def test_a_question_stays_in_the_register(self):
        self.base = self.commit({
            _FRONTIER: frontier_test.GOOD,
            _REGISTER: questions.dump(_NUMBERED)
        })
        fewer = {'the_gap': _NUMBERED['the_gap']}
        self.commit({_REGISTER: questions.dump(fewer)})
        report = self._check()
        self._assert_problem(report, 'question "another_gap" was removed')
        self._assert_problem(report,
                             'question "another_gap" is not in the register')

    def test_a_number_is_used_once_across_domains(self):
        self.base = self.commit({
            'domains/other/questions.json':
                questions.dump({'elsewhere': _NUMBERED['the_gap']})
        })
        self.commit({
            _FRONTIER: frontier_test.GOOD,
            _REGISTER: questions.dump(_NUMBERED)
        })
        self._assert_problem(self._check(),
                             'Q1 is in the registers of other and toy')

    def test_a_strict_survey_changes_only_the_open_questions(self):
        self.commit({
            _FRONTIER: frontier_test.GOOD,
            _REGISTER: questions.dump(_NUMBERED),
            'domains/toy/runs.json': '{}\n',
            # The agent's review of the survey.
            'domains/toy/frontier_review_agent.md': 'Review.\n',
        })
        self.assertEqual(self._check(strict=True).problems, [])
        self.commit({'lean/LoopGT/Domains/Toy/Proofs.lean': 'x'})
        self._assert_problem(
            self._check(strict=True),
            'lean/LoopGT/Domains/Toy/Proofs.lean: a pull request that changes '
            'the open questions of toy changes nothing but')
        self.assertEqual(self._check().problems, [])

    def test_a_literature_finding_retires_a_question_with_a_link(self):
        self.base = self.commit({
            _FRONTIER: frontier_test.GOOD,
            _REGISTER: questions.dump(_NUMBERED)
        })
        gone = frontier_test.GOOD.split('\n## ')
        kept = [part for part in gone if '`another_gap`' not in part]
        self.assertEqual(len(kept), len(gone) - 1)
        retired = json.loads(questions.dump(_NUMBERED))
        retired['another_gap'].update(status=questions.KNOWN,
                                      source='A paper, Theorem 2')
        self.commit({
            _FRONTIER: '\n## '.join(kept),
            _REGISTER: questions.dump(retired)
        })
        self._assert_problem(self._check(strict=True),
                             'needs a "source" with a link')
        retired['another_gap']['source'] += ', https://example.org/paper'
        self.commit({_REGISTER: questions.dump(retired)})
        self.assertEqual(self._check(strict=True).problems, [])

    def test_survey_needs_no_review(self):
        self.commit({_FRONTIER: 'Open.\n'})
        for strict in (False, True):
            report = self._check(strict)
            self.assertEqual(report.problems, [])
            self.assertIn('This pull request touches no result.', report.notes)


_CHALLENGE_JSON = 'domains/toy/challenges/worst_ratio.json'
_CHALLENGE_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
_CHALLENGE_NAMESPACE = 'LoopGT.Toy.Challenges.WorstRatio'
_CHALLENGE_CALIBRATION = (
    'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean')
_CHALLENGE_TARGETS = 'domains/toy/challenges/worst_ratio/calibration.json'


def _challenge(question: str = 'worst_ratio',
               record: dict | None = None,
               namespace: str | None = None,
               calibration: str | None = None) -> dict[str, str]:
    """The files of a drafted challenge, both files of its calibration
    included if its record has one.

    Args:
        question: The question.
        record: As ``fake_repo.challenge_record`` returns it, with the
            calibration under ``calibration``.
        namespace: The namespace that its Lean file opens.
        calibration: The namespace that the calibration's file opens.
    """
    camel = ''.join(part.capitalize() for part in question.split('_'))
    namespace = namespace or f'LoopGT.Toy.Challenges.{camel}'
    record = dict(record or fake_repo.challenge_record(question))
    targets = record.pop('calibration', None)
    files = {
        f'domains/toy/challenges/{question}.json': json.dumps(record) + '\n',
        f'lean/LoopGT/Domains/Toy/Challenges/{camel}.lean':
            f'namespace {namespace}\n\ndef lower (c : Rat) : Prop := True\n'
            f'\nend {namespace}\n',
    }
    if targets is not None:
        calibration = calibration or f'{namespace}.Calibration'
        path = f'lean/LoopGT/Domains/Toy/Challenges/{camel}/Calibration.lean'
        files[path] = (f'namespace {calibration}\n\ndef Stmt_a : Prop := '
                       f'True\n\nend {calibration}\n')
    if targets is not None:
        files[f'domains/toy/challenges/{question}/calibration.json'] = (
            json.dumps({
                'challenge': f'toy@{question}',
                'targets': targets
            }) + '\n')
    return files


class _DraftTestCase(_GateTestCase):
    """A base with a frozen Setup and open questions."""

    def setUp(self):
        super().setUp()
        register = {
            question: {
                'number': number,
                'title': question,
                'listed': '2026-11-30',
                'status': status,
                **({
                    'source': fake_repo.BASELINE
                } if status == 'known' else {})
            } for number, (question,
                          status) in enumerate((('worst_ratio', 'open'),
                                                ('second_one', 'open'),
                                                ('settled', 'known')), 1)
        }
        self.write({
            'lean/LoopGT/Domains/Toy/Setup.lean': 'def setup := 1\n',
            'lean/LoopGT/Domains/Toy/Statements.lean': 'def s := 1\n',
            _REGISTER: json.dumps(register),
            freeze.LIST_NAME: 'domains/toy/domain.json\n'
                              'lean/LoopGT/Domains/Toy/Setup.lean\n'
                              'lean/LoopGT/Domains/Toy/Statements.lean\n',
        })
        self.lock()
        self.base = self.commit({})


class ChallengeDraftTest(_DraftTestCase):
    """Under the strict rules, a challenge is drafted alone."""

    def test_a_new_challenge_alone_passes(self):
        self.commit(_challenge())
        report = self._check(strict=True)
        self.assertEqual(report.problems, [])

    def test_a_challenge_without_a_calibration_passes(self):
        self.commit(
            _challenge(record=fake_repo.challenge_record(calibrated=False)))
        self.assertEqual(self._check(strict=True).problems, [])

    def test_the_proofs_of_its_calibration_may_come_with_it(self):
        proof = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration/'
        self.commit({
            **_challenge(), f'{proof}Proof.lean': 'theorem a : True '
                                                  ':= trivial\n'
        })
        self.assertEqual(self._check(strict=True).problems, [])

    def test_another_file_of_the_challenges_folder_fails(self):
        other = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Other.lean'
        self.commit({**_challenge(), other: 'def x := 1\n'})
        self._assert_problem(self._check(strict=True), 'exactly one new')

    def test_a_maintainer_is_not_bound_by_the_strict_rule(self):
        self.commit({**_challenge(), 'docs/x.md': 'x\n'})
        self.assertEqual(self._check().problems, [])

    def test_another_file_fails(self):
        self.commit({**_challenge(), 'docs/x.md': 'x\n'})
        self._assert_problem(self._check(strict=True),
                             'docs/x.md: a pull request that drafts')

    def test_a_review_fails(self):
        review = 'domains/toy/challenges/worst_ratio_review_agent.md'
        self.commit({**_challenge(), review: 'VERDICT: APPROVE\n'})
        self._assert_problem(self._check(strict=True), '_review_agent.md')

    def test_two_challenges_fail(self):
        self.commit({**_challenge(), **_challenge('second_one')})
        self._assert_problem(self._check(strict=True), 'exactly one new')

    def test_a_lean_file_alone_fails(self):
        self.commit({_CHALLENGE_LEAN: _challenge()[_CHALLENGE_LEAN]})
        self._assert_problem(self._check(strict=True), 'exactly one new')

    def test_a_missing_lean_file_fails(self):
        self.commit({_CHALLENGE_JSON: _challenge()[_CHALLENGE_JSON]})
        self._assert_problem(self._check(strict=True), 'is missing')

    def test_changing_a_challenge_of_the_base_fails(self):
        self.base = self.commit(_challenge())
        files = _challenge()
        files[_CHALLENGE_LEAN] += '-- changed\n'
        self.commit(files)
        self._assert_problem(self._check(strict=True), 'exists at the base')

    def test_a_malformed_challenge_fails(self):
        record = fake_repo.challenge_record()
        record['lower']['predicate'] = 'Tighter'
        self.commit(_challenge(record=record))
        self._assert_problem(self._check(strict=True), 'predicate')

    def test_a_question_that_is_not_open_fails(self):
        self.commit(_challenge('settled'))
        self._assert_problem(self._check(strict=True), 'not an open question')
        self.base = self.commit({}, 'reset')
        self.commit(_challenge('nowhere'))
        self._assert_problem(self._check(strict=True), 'not an open question')

    def test_a_draft_setup_fails(self):
        self.base = self.commit({freeze.LIST_NAME: ''})
        self.lock()
        self.base = self.commit({})
        self.commit(_challenge())
        self._assert_problem(self._check(strict=True),
                             'Setup of toy is a draft')

    def test_the_lean_file_opens_the_challenges_namespace(self):
        self.commit(_challenge(namespace='LoopGT.Toy.Elsewhere'))
        self._assert_problem(self._check(strict=True),
                             f'namespace {_CHALLENGE_NAMESPACE}')

    def test_a_namespace_in_a_line_comment_is_no_namespace(self):
        # Lean runs a line comment to the next line break, past a carriage
        # return that stands alone: this file opens LoopGT.Toy.Elsewhere.
        self.commit(
            _challenge(namespace=f'LoopGT.Toy.Elsewhere -- \rnamespace '
                       f'{_CHALLENGE_NAMESPACE}'))
        self._assert_problem(self._check(strict=True),
                             f'namespace {_CHALLENGE_NAMESPACE}')

    def test_a_claim_that_changes_a_challenge_fails(self):
        self.commit({**_research(), **_challenge()})
        self.commit(_reviewed())
        for strict in (False, True):
            with self.subTest(strict=strict):
                self._assert_problem(
                    self._check(strict), f'{_CHALLENGE_JSON}: a pull request '
                    'that touches a result must not change a challenge')


class CalibrationDraftTest(_DraftTestCase):
    """The calibration of a drafted challenge: both of its files, the list of
    its targets in its own folder."""

    def test_a_declared_calibration_must_be_added(self):
        for path in (_CHALLENGE_CALIBRATION, _CHALLENGE_TARGETS):
            with self.subTest(path=path):
                files = _challenge()
                del files[path]
                self.commit(files)
                self._assert_problem(self._check(strict=True),
                                     f'{path} is missing')
                self.git('reset', '-q', '--hard', self.base)

    def test_a_calibration_in_its_json_file_fails(self):
        # As challenges were written before calibration.json, alone or with
        # it.
        files = _challenge()
        listed = json.dumps({
            **json.loads(files[_CHALLENGE_JSON]), 'calibration':
                json.loads(files[_CHALLENGE_TARGETS])['targets']
        }) + '\n'
        for files in ({
                **files, _CHALLENGE_JSON: listed
        }, {
                _CHALLENGE_JSON: listed,
                _CHALLENGE_LEAN: files[_CHALLENGE_LEAN]
        }):
            with self.subTest(files=sorted(files)):
                self.commit(files)
                self._assert_problem(
                    self._check(strict=True),
                    f"{_CHALLENGE_JSON}: unknown keys ['calibration']")
                self.git('reset', '-q', '--hard', self.base)

    def test_its_folder_holds_its_calibration_json_alone(self):
        for name in ('calibration_review_agent.md', 'notes.md'):
            with self.subTest(name=name):
                path = f'domains/toy/challenges/worst_ratio/{name}'
                self.commit({**_challenge(), path: 'x\n'})
                self._assert_problem(
                    self._check(strict=True), f'{path}: a pull request that '
                    'drafts the challenge toy@worst_ratio changes nothing but')
                self.git('reset', '-q', '--hard', self.base)

    def test_a_draft_may_add_the_records_of_its_sources(self):
        path = 'domains/toy/challenges/worst_ratio/sources.json'
        self.commit({**_challenge(), path: '{"sources": []}\n'})
        self.assertEqual(self._check(strict=True).problems, [])

    def test_a_draft_adds_no_list_of_unverified_sources(self):
        path = 'domains/toy/challenges/worst_ratio/unverified.json'
        self.commit({**_challenge(), path: '{"unverified_sources": []}\n'})
        self._assert_problem(
            self._check(strict=True), f'{path}: a pull request that '
            'drafts the challenge toy@worst_ratio changes nothing but')

    def test_the_records_of_a_challenge_of_the_base_stay(self):
        path = 'domains/toy/challenges/worst_ratio/sources.json'
        self.base = self.commit({**_challenge(), path: '{"sources": []}\n'})
        self.commit({path: '{"sources": [{"title": "x"}]}\n'})
        self._assert_problem(self._check(strict=True), 'exists at the base')

    def test_the_folder_of_another_question_is_another_challenge(self):
        other = 'domains/toy/challenges/second_one/calibration.json'
        self.commit({**_challenge(), other: '{}\n'})
        self._assert_problem(self._check(strict=True), 'exactly one new')

    def test_the_calibration_opens_its_namespace(self):
        self.commit(_challenge(calibration='LoopGT.Toy.Elsewhere'))
        self._assert_problem(self._check(strict=True),
                             f'namespace {_CHALLENGE_NAMESPACE}.Calibration')


_CERTIFICATE_FILES = {
    fake_repo.CERTIFICATE_DECLARATION:
        json.dumps({
            'challenge': 'toy@worst_ratio',
            'side': 'lower',
            'objects': [['xs']]
        }),
    fake_repo.CERTIFICATE_MODULE:
        'namespace LoopGT.Toy.Challenges.WorstRatio.Certificate\n',
}


class CertificateDraftTest(_DraftTestCase):
    """A challenge's certificate module: with its draft, or alone, added to
    a challenge of the base."""

    def test_it_comes_with_its_draft(self):
        self.commit({**_challenge(), **_CERTIFICATE_FILES})
        self.assertEqual(self._check(strict=True).problems, [])

    def test_it_is_added_alone_to_a_challenge_of_the_base(self):
        self.base = self.commit(_challenge())
        self.commit(_CERTIFICATE_FILES)
        self.assertEqual(self._check(strict=True).problems, [])

    def test_alone_it_comes_with_nothing_else(self):
        self.base = self.commit(_challenge())
        self.commit({**_CERTIFICATE_FILES, 'docs/x.md': 'x\n'})
        self._assert_problem(
            self._check(strict=True), 'docs/x.md: a pull request that adds '
            'the certificate module of toy@worst_ratio changes nothing else')

    def test_it_is_never_changed(self):
        self.base = self.commit({**_challenge(), **_CERTIFICATE_FILES})
        self.commit({
            fake_repo.CERTIFICATE_MODULE:
                _CERTIFICATE_FILES[fake_repo.CERTIFICATE_MODULE] + '-- x\n'
        })
        self._assert_problem(self._check(strict=True), 'exists at the base')

    def test_both_files_or_neither(self):
        for path, text in _CERTIFICATE_FILES.items():
            with self.subTest(path=path):
                self.commit({**_challenge(), path: text})
                other = set(_CERTIFICATE_FILES) - {path}
                self._assert_problem(self._check(strict=True),
                                     f'{other.pop()} is missing')
                self.git('reset', '-q', '--hard', self.base)

    def test_its_declaration_and_its_namespace(self):
        for path, text, message in (
            (fake_repo.CERTIFICATE_DECLARATION,
             json.dumps({
                 'challenge': 'toy@worst_ratio',
                 'side': 'refutation',
                 'objects': []
             }), '"side" is one of lower'),
            (fake_repo.CERTIFICATE_MODULE, 'namespace LoopGT.Toy\n',
             'namespace LoopGT.Toy.Challenges.WorstRatio.Certificate'),
        ):
            with self.subTest(path=path):
                self.commit({**_challenge(), **_CERTIFICATE_FILES, path: text})
                self._assert_problem(self._check(strict=True), message)
                self.git('reset', '-q', '--hard', self.base)


class StrictRulesTest(_GateTestCase):
    """The shape of a pull request that is not a maintainer's: rounds."""

    def test_strict_pull_request_with_two_commits_passes(self):
        self.commit(_research())
        self.commit(_reviewed())
        self.assertEqual(self._check(strict=True).problems, [])

    def test_main_applies_the_rules_of_the_author(self):
        self.commit(_research())
        self.commit(_reviewed())
        self.commit({f'{_RESULT}/summary.md': 'A third commit.\n'})
        for branch, author, code in (('fix', 'owner', 0), ('agent/x', 'owner',
                                                           1), ('fix',
                                                                'outsider', 1),
                                     ('fix', 'example-bot[bot]', 1)):
            output = io.StringIO()
            with contextlib.redirect_stdout(output), mock.patch.object(
                    maintainers, 'load', return_value=frozenset({'owner'})):
                found = review_gate.main([
                    '--root',
                    str(self.root), '--base', self.base, '--head', 'HEAD',
                    '--branch', branch, '--author', author
                ])
            self.assertEqual(found, code, output.getvalue())
            self.assertIn(f'author "{author}"', output.getvalue())

    def test_strict_approval_below_substantive_is_final(self):
        for grade in ('INCREMENTAL', 'KNOWN'):
            with self.subTest(grade=grade):
                self.base = self.commit({})
                self.commit(_research())
                self.commit(_reviewed('APPROVE', grade))
                self.assertEqual(self._check(strict=True).problems, [])

    def test_strict_new_review_under_the_current_rubric_passes(self):
        self.commit(_research())
        self.commit({
            **_review('REJECT', ''), _RECORD:
                _record(status='rejected', review_verdict='REJECT')
        })
        self._assert_problem(self._check(strict=True), 'earlier rubric')
        self.commit({
            f'{_RESULT}/response.md':
                'A new review under the current rubric.\n',
            _RECORD:
                _record(review_verdict='REJECT'),
        })
        self.commit(_reviewed('APPROVE', 'KNOWN'))
        self.assertEqual(self._check(strict=True).problems, [])

    def test_strict_pull_request_with_three_commits_fails(self):
        self.commit(_research())
        self.commit({f'{_RESULT}/evidence.md': 'More.\n'})
        self.commit(_review())
        self._assert_problem(self._check(strict=True),
                             'two commits per review round')

    def test_strict_pull_request_with_two_rounds_passes(self):
        self.commit(_research())
        self.commit(_reviewed('REVISE'))
        self.commit({
            f'{_RESULT}/response.md': 'Done.\n',
            f'{_RESULT}/claim.md': 'The narrower claim.\n',
        })
        self.commit(_reviewed())
        self.assertEqual(self._check(strict=True).problems, [])

    def test_strict_pull_request_beyond_the_last_round_fails(self):
        for round_number in range(review_gate.MAX_ROUNDS + 1):
            self.commit({f'{_RESULT}/claim.md': f'Claim {round_number}.\n'})
            self.commit(_review('REVISE' if round_number else 'APPROVE'))
        self._assert_problem(self._check(strict=True), 'at most 5 rounds')

    def test_strict_pull_request_under_revision_is_not_complete(self):
        self.commit(_research())
        self.commit(_review('REVISE'))
        self._assert_problem(self._check(strict=True), 'still under review')
        self.assertEqual(self._check().problems, [])

    def test_strict_pull_request_with_a_dropped_claim_passes(self):
        for verdict in ('REVISE', 'REJECT'):
            with self.subTest(verdict=verdict):
                self.base = self.commit({})
                self.commit(_research(status='rejected'))
                self.commit(_review(verdict))
                self.assertEqual(self._check(strict=True).problems, [])

    def test_strict_rejected_claim_needs_the_status(self):
        self.commit(_research())
        self.commit(_review('REJECT'))
        self._assert_problem(self._check(strict=True), 'status to "rejected"')

    def test_strict_review_commit_must_change_the_review(self):
        self.commit(_research())
        self.commit(_review())
        self.commit({f'{_RESULT}/claim.md': 'Changed.\n'})
        self.commit({f'{_RESULT}/review_literature.md': 'Again.\n'})
        report = self._check(strict=True)
        self._assert_problem(report, 'round 2 (')
        self._assert_problem(report, 'does not change any review.md')

    def test_strict_review_commit_may_not_change_proofs(self):
        self.commit(_research())
        self.commit({**_review(), 'lean/LoopGT/Domains/Toy/Proofs.lean': 'y'})
        self._assert_problem(self._check(strict=True),
                             'the review commit of round 1 may')

    def test_strict_review_commit_may_not_change_the_claims_proof(self):
        self.commit(_research())
        self.commit({**_reviewed(), _CLAIM_PROOF: 'theorem betterBound\n'})
        self._assert_problem(self._check(strict=True),
                             'the review commit of round 1 may')

    def test_strict_claim_may_change_files_in_its_own_folder(self):
        self.commit({
            **_research(),
            f'{_CLAIM_LEAN[:-5]}/Step.lean':
                'theorem step : True := trivial\n',
        })
        self.commit(_reviewed())
        self.assertEqual(self._check(strict=True).problems, [])

    def test_strict_claim_may_not_change_shared_lean_files(self):
        self.commit({**_research(), _PROOFS: 'theorem betterBound\n'})
        self.commit(_reviewed())
        report = self._check(strict=True)
        self._assert_problem(report, f'{_PROOFS}: under the strict rules')
        self.assertEqual(len(report.problems), 1, report.problems)
        # A pull request that touches no result, such as a calibration
        # run's, may change them.
        self.base = self.commit({})
        self.commit({_PROOFS: 'theorem calibration\n'})
        self.assertEqual(self._check(strict=True).problems, [])

    def test_strict_claim_may_not_change_another_claims_files(self):
        other = 'lean/LoopGT/Domains/Toy/Claims/OtherClaim'
        self.base = self.commit({
            'domains/toy/claims/other_claim.json': '{}\n',
            f'{other}.lean': 'def Stmt_other : Prop := True\n',
            f'{other}/Proof.lean': 'theorem other : Stmt_other := trivial\n',
        })
        self.commit({**_research(), f'{other}/Proof.lean': 'changed\n'})
        self.commit(_reviewed())
        self._assert_problem(self._check(strict=True),
                             f'{other}/Proof.lean: under the strict rules')

    def test_strict_new_claim_outside_its_namespace_fails(self):
        self.commit({
            **_research(), _CLAIM_JSON:
                json.dumps({
                    'theorem': 'LoopGT.Toy.betterBound',
                    'statement': f'{_NAMESPACE}.Stmt_betterBound'
                })
        })
        self.commit(_reviewed())
        report = self._check(strict=True)
        self._assert_problem(
            report, 'the theorem "LoopGT.Toy.betterBound" of a new '
            f"claim must be declared in the claim's namespace {_NAMESPACE}")
        self.assertEqual(len(report.problems), 1, report.problems)
        # A claim that the base already has keeps its names.
        self.base = self.commit({})
        self.commit({f'{_RESULT}/claim.md': 'Changed.\n'})
        self.commit(_reviewed('APPROVE', 'KNOWN'))
        self.assertEqual(self._check(strict=True).problems, [])

    def test_strict_new_claim_with_the_files_of_another_claim_fails(self):
        # ``better__bound`` has the namespace, the statement file and the
        # proof folder of ``better_bound``, whose Lean files a pull request
        # of the new claim could then change as its own.
        other = 'domains/toy/claims/better__bound.json'
        self.base = self.commit({other: '{}\n'})
        self.commit(_research())
        self.commit(_reviewed())
        report = self._check(strict=True)
        self._assert_problem(
            report, f'{_CLAIM_JSON}: the name of a new claim gives the '
            'namespace and the Lean files of the claim "better__bound" '
            f'({_NAMESPACE})')
        self.assertEqual(len(report.problems), 1, report.problems)
        # The owner's rules do not ask.
        self.assertEqual(self._check().problems, [])

    def test_strict_research_commit_may_not_contain_a_review(self):
        self.commit({**_research(), f'{_RESULT}/review_literature.md': 'x'})
        self.commit({_REVIEW: 'SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n'})
        self._assert_problem(self._check(strict=True),
                             'the research commit of round 1 must not contain')


class SealCheckTest(fake_repo.TestCase):
    """Seals that a pull request adds must record the review it contains."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        lock_fixture.publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.base = self._commit('Base')
        fake_repo.write_claim(self.root)
        self._commit('Research')
        seal.seal(self.root,
                  'toy:better_bound',
                  fake_repo.review(self.root, 'toy:better_bound').run_id,
                  runner=fake_repo.lean_ok)
        lock_fixture.publish_runs(self.root)

    def _commit(self, message: str) -> str:
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m', message)
        return fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def _seal(self, **review) -> None:
        found = freeze.read_lock(self.root)
        entry = found.units['toy:better_bound']
        freeze.write_lock(
            self.root,
            freeze.Lock(
                found.schema, {
                    **found.units, 'toy:better_bound': {
                        **entry, 'review': {
                            **entry['review'],
                            **review
                        }
                    }
                }, found.attestations))

    def _problems(self) -> list[str]:
        head = self._commit('Seal')
        return review_gate.check(self.root, self.base, head).problems

    def test_matching_seal_passes_with_a_note(self):
        head = self._commit('Seal')
        report = review_gate.check(self.root, self.base, head)
        self.assertEqual(report.problems, [])
        self.assertIn(review_gate.RUNS_NOTE, report.notes)

    def test_changed_review_fails(self):
        self._seal(sha256='0' * 64)
        self.assertTrue(
            any('differs from the review' in problem
                for problem in self._problems()))

    def test_review_by_the_wrong_role_fails(self):
        self._seal(run_id='20261119T000000Z-prover-fake-ab12')
        self.assertTrue(
            any('which played "prover"' in problem
                for problem in self._problems()))

    def test_wrong_review_file_fails(self):
        self._seal(file='results/other/review.md')
        self.assertTrue(
            any('names review file' in problem for problem in self._problems()))


if __name__ == '__main__':
    unittest.main()
