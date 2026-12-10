"""Tests of the site: a question's challenge, in its card and the index."""

import json
import pathlib
import re
import unittest

from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.records import paper_runs
from loopgt.records import searched
from loopgt.records import unit_runs
from loopgt.website import build
from loopgt.website import chain_wording
from loopgt.website import figure_wording
from loopgt.website import wording
from tests import fake_repo
from tests import website_fixture as fixture
from tests.records import paper_runs_test
from tests.records import unit_runs_test

_UNIT = 'toy@toy_tree_games'
_CHALLENGE_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/ToyTreeGames.lean'
_SETUP_LEAN = 'lean/LoopGT/Domains/Toy/Setup.lean'
_THEOREMS = tuple(target['theorem']
                  for target in fake_repo.calibration_record('toy_tree_games'))
_SEALED_AT = '2026-11-30T10:00:00+00:00'
_ATTESTED_AT = '2026-12-01T09:00:00+00:00'


def _text(page: str) -> str:
    """Returns the text of a page, without its markup; a place where a
    line may break, ``<wbr>``, is no space."""
    page = page.replace('<wbr>', '')
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


def review_run(root: pathlib.Path,
               unit_name: str,
               review_kind: str = 'content') -> str:
    """Writes an approving review of a unit and the record of the run that
    wrote it, as the launcher records one (``seal.review_scope``).

    Returns:
        The run's id.
    """
    unit = seal.parse_unit(unit_name)
    review = root / (seal.review_file(unit) if review_kind == 'content'
                     else challenges.calibration_review_file(
                         unit.domain, unit.question))
    review.parent.mkdir(parents=True, exist_ok=True)
    review.write_text('Looks right.\n\nVERDICT: APPROVE\n')
    files, imports = seal.review_scope(root, unit, review_kind)
    return fake_repo.write_run(root,
                               unit_name,
                               review_kind=review_kind,
                               reviewed_files=files,
                               reviewed_imports=imports,
                               review_sha256=freeze.digest(review))


class ChallengeTest(fixture.SiteTestCase):
    """A question's challenge decides its review level."""

    def setUp(self):
        super().setUp()
        # A seal and an audit start with ``freeze check``, which wants the
        # review that each seal names, with its digest, and ``frozen.lock``.
        lock = json.loads((self.root / 'sealed.lock').read_text())
        for entry in lock['units'].values():
            review = entry.get('review')
            if review is None:
                continue
            path = self.root / review['file']
            if not path.is_file():
                path.write_text(fixture.review('APPROVE', 'KNOWN'))
            review['sha256'] = freeze.digest(path)
        (self.root / 'sealed.lock').write_text(json.dumps(lock))
        freeze.lock(self.root)
        self.commit({})
        self.assertEqual(freeze.check(self.root), [])

    def _files(self) -> dict[str, str]:
        return build.files(self.corpus())

    def _question(self) -> dict:
        """The entry of Q1 in the index of the questions."""
        return json.loads(self._files()['index.json'])['questions'][0]

    def _add_challenge(self,
                       sealed: bool,
                       calibrated: bool = True,
                       lean: str | None = None) -> None:
        """Adds a challenge of Q1, sealed or a draft, whose seal records its
        calibration unless told otherwise, and whose Lean file is ``lean``
        if it is given."""
        fake_repo.write_challenge(
            self.root,
            question='toy_tree_games',
            record=fake_repo.challenge_record('toy_tree_games'))
        if lean is not None:
            (self.root / _CHALLENGE_LEAN).write_text(lean)
        if sealed:
            with fake_repo.at(_SEALED_AT):
                seal.seal(self.root,
                          _UNIT,
                          review_run(self.root, _UNIT),
                          skip_build=not calibrated,
                          runner=fake_repo.lean_from_proved_file)
        self.commit({})

    def _attest(self) -> str:
        """Records the calibration of the sealed challenge after its seal;
        returns the record's key."""
        with fake_repo.at(_ATTESTED_AT):
            key, _ = seal.attest(self.root,
                                 _UNIT,
                                 review_run(self.root, _UNIT, 'calibration'),
                                 runner=fake_repo.lean_from_proved_file)
        self.commit({})
        return key

    def test_a_question_takes_the_level_of_its_challenge(self):
        self._add_challenge(sealed=False)
        found = {
            entry['label']: entry
            for entry in json.loads(self._files()['index.json'])['questions']
        }
        self.assertEqual(found['Q1']['level'], 'draft')
        self.assertEqual(found['Q1']['challenge']['level'], 'draft')
        self._add_challenge(sealed=True)
        files = self._files()
        found = {
            entry['label']: entry
            for entry in json.loads(files['index.json'])['questions']
        }
        tree = found['Q1']
        self.assertEqual(tree['level'], 'agent')
        head = self.corpus().head.hash
        self.assertEqual(
            tree['challenge'], {
                'unit': _UNIT,
                'level': 'agent',
                'kind': 'bound',
                'lean_file': wording.file_url(head, _CHALLENGE_LEAN),
                'namespace': 'LoopGT.Toy.Challenges.ToyTreeGames',
                'definitions': ['LoopGT.Toy.Challenges.ToyTreeGames.lower'],
                'sides': {
                    'lower': {
                        'predicate': 'RaisesLowerBound',
                        'type': 'Rat',
                        'baseline': fake_repo.BASELINE,
                    }
                },
                'history': [{
                    'kind': 'baseline',
                    'side': 'lower',
                    'citation': fake_repo.BASELINE
                }],
                'calibration': {
                    'theorems': list(_THEOREMS),
                    'recorded': '2026-11-30',
                    'uncalibrated': None
                },
                'stale': [],
                'searched': [],
            })
        self.assertEqual(found['Q2']['level'], 'draft')
        self.assertIsNone(found['Q2']['challenge'])
        card = files['q/1.md']
        self.assertIn('*   **Review level.** Agent\n', card)
        self.assertNotIn(f'**{wording.CARD_STALE}.**', card)
        self.assertIn(
            f'*   **Challenge.** {wording.file_url(head, _CHALLENGE_LEAN)}\n',
            card)
        self.assertIn('\n## Challenge\n\n', card)
        self.assertIn(
            '*   `LoopGT.Toy.Challenges.ToyTreeGames.lower c`, with '
            '`c : Rat`: a lower bound above the published one through '
            f'`RaisesLowerBound`. It beats {fake_repo.BASELINE}\n', card)
        self.assertIn('Its calibration: 2 theorem(s) about its definitions',
                      card)
        page = _text(files['questions/toy_tree_games.html'])
        self.assertIn(_UNIT, page)
        self.assertIn(
            'calibrated: 2 theorem(s) that Lean proves, recorded 2026-11-30',
            page)
        self.assertIn(f'**Challenge.** {wording.CARD_CHALLENGE_NONE}',
                      files['q/2.md'])

    def test_a_challenge_sealed_without_its_calibration_says_so(self):
        self._add_challenge(sealed=True, calibrated=False)
        files = self._files()
        card = files['q/1.md']
        self.assertIn('It is not calibrated (no calibration of', card)
        self.assertIn('so no solution of it is sealed', card)
        self.assertIn(wording.CHALLENGE_UNCALIBRATED,
                      _text(files['questions/toy_tree_games.html']))
        self.assertEqual(
            self._question()['challenge']['calibration'], {
                'theorems': [],
                'recorded': None,
                'uncalibrated': seal.uncalibrated(self.root, _UNIT)
            })

    def test_a_calibration_attested_after_the_seal_comes_from_its_record(self):
        self._add_challenge(sealed=True, calibrated=False)
        key = self._attest()
        calibration = self._question()['challenge']['calibration']
        self.assertEqual(
            calibration, {
                'theorems': list(_THEOREMS),
                'recorded': '2026-12-01',
                'uncalibrated': None
            })
        self.assertIn(
            'calibrated: 2 theorem(s) that Lean proves, recorded 2026-12-01',
            _text(self._files()['questions/toy_tree_games.html']))
        # Withdrawn, the record no longer counts, whatever the files say.
        seal.revoke(self.root, key, 'Its distinguishing target is wrong.')
        self.commit({})
        calibration = self._question()['challenge']['calibration']
        self.assertEqual((calibration['theorems'], calibration['recorded']),
                         ([], None))
        self.assertIn('no calibration of', calibration['uncalibrated'])

    def test_a_migrated_seal_shows_its_record(self):
        fake_repo.write_challenge(
            self.root,
            question='toy_tree_games',
            record=fake_repo.challenge_record('toy_tree_games'))
        fake_repo.migrated_seal(self.root, _UNIT)
        self.commit({})
        self.assertEqual(
            self._question()['challenge']['calibration'], {
                'theorems': list(_THEOREMS),
                'recorded': '2026-12-01',
                'uncalibrated': None
            })

    def test_a_stale_challenge_keeps_its_level_and_says_why(self):
        self._add_challenge(
            sealed=True,
            lean=('module\n\npublic import LoopGT.Domains.Toy.Setup\n\n'
                  'namespace LoopGT.Toy.Challenges.ToyTreeGames\n'))
        self.assertEqual(self._question()['challenge']['stale'], [])
        self.commit({_SETUP_LEAN: 'def setup := 2\n'})
        entry = self._question()
        reasons = seal.stale(self.root, _UNIT)
        self.assertIn(
            f'{_SETUP_LEAN}, which it imports, changed after its seal', reasons)
        self.assertEqual(entry['challenge']['level'], 'agent')
        self.assertEqual(entry['challenge']['stale'], reasons)
        self.assertIn('is stale',
                      entry['challenge']['calibration']['uncalibrated'])
        files = self._files()
        self.assertIn(f'*   **{wording.CARD_STALE}.** {wording.stale(reasons)}',
                      files['q/1.md'])
        self.assertIn(
            wording.CHALLENGE_STALE.format(reasons='; '.join(reasons)),
            _text(files['questions/toy_tree_games.html']))

    def test_the_history_of_bounds_lists_verified_solutions(self):
        self._add_challenge(sealed=True)
        solved = {
            'id': 'tree_lower_7_over_4',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound.',
            'trust_level': 'L1',
            'status': 'verified',
            'lean_theorem': 'LoopGT.Toy.TreeLower7Over4.solution',
            'solves': {
                'challenge': _UNIT,
                'side': 'lower',
                'value': '7/4'
            },
            'declared': {
                'agent': 'some agent 1.0',
                'model': 'some-model'
            },
        }
        open_one = {
            **solved, 'id': 'tree_lower_2',
            'status': 'candidate',
            'solves': {
                **solved['solves'], 'value': '2'
            }
        }
        seals = json.loads((self.root / 'sealed.lock').read_text())
        seals['units']['toy:tree_lower_7_over_4'] = {
            'kind': 'claim',
            'sealed_at': '2026-12-01T10:00:00+00:00',
            'files': {},
            'imports': {},
            'derived': {}
        }
        self.commit({
            'results/tree_lower_7_over_4/result.json': json.dumps(solved),
            'results/tree_lower_2/result.json': json.dumps(open_one),
            'sealed.lock': json.dumps(seals),
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        site = wording.pages_url()
        self.assertEqual(entry['challenge']['history'], [{
            'kind': 'baseline',
            'side': 'lower',
            'citation': fake_repo.BASELINE
        }, {
            'kind': 'solution',
            'side': 'lower',
            'value': '7/4',
            'result': 'tree_lower_7_over_4',
            'page': f'{site}results/tree_lower_7_over_4.html',
            'day': '2026-12-01',
            'trust_level': 'L1',
            'author': 'Test',
            'declared': {
                'agent': 'some agent 1.0',
                'model': 'some-model',
                'runs': 0
            },
            'assuming': None,
        }])
        card = files['q/1.md']
        self.assertIn(f'\n## {wording.CARD_BOUNDS}\n', card)
        self.assertIn(
            '*   2026-12-01, lower 7/4: '
            f'{site}results/tree_lower_7_over_4.html, trust level L1, added '
            'by Test; declared: some agent 1.0, some-model\n', card)
        self.assertNotIn('tree_lower_2', card)
        page = _text(files['questions/toy_tree_games.html'])
        self.assertIn(wording.QUESTION_BOUNDS, page)
        self.assertIn(
            '2026-12-01, lower 7/4 tree_lower_7_over_4 trust level L1; added '
            'by Test; some agent 1.0, some-model', page)

    def test_every_count_of_questions_says_the_same(self):
        self._add_challenge(sealed=True)
        solved = {
            'id': 'tree_lower_7_over_4',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound.',
            'trust_level': 'L1',
            'status': 'verified',
            'solves': {
                'challenge': _UNIT,
                'side': 'lower',
                'value': '7/4'
            },
        }
        register = json.loads(json.dumps(fixture.REGISTER))
        register['toy_tree_games'].update(status='answered',
                                          answered_by=solved['id'])
        tree = fixture.FRONTIER.index('## Tree games')
        star = fixture.FRONTIER.index('## Star games')
        self.commit({
            'results/tree_lower_7_over_4/result.json':
                json.dumps(solved),
            'domains/toy/questions.json':
                json.dumps(register),
            'domains/toy/frontier.md':
                fixture.FRONTIER[:tree] + fixture.FRONTIER[star:],
        })
        files = self._files()
        # Its parts add up to those listed, as the badges of the list do.
        words = ('3 listed: 1 open (1 with no solution yet), 1 answered, 1 '
                 'superseded · 1 solution')
        self.assertIn(f'1 open question {words}', _text(files['index.html']))
        self.assertIn(f'Open questions {words}', _text(files['papers.html']))
        self.assertIn(words, _text(files['models.html']))
        self.assertIn(words, _text(files['models/toy.html']))
        listed = _text(files['questions.html'])
        self.assertEqual(listed.count(words), 2)
        # Its own solution answered it: under the question once, as a
        # solution.
        self.assertIn(
            'Q1 Tree games Left the list Answered Lower bound 7/4 Lean, L1 '
            f'{chain_wording.NOT_GRADED} ', listed)
        self.assertEqual(listed.count('Lower bound 7/4'), 1)
        # A claim answered it: it follows the solution, and no gap is drawn
        # as if open.
        register['toy_tree_games']['answered_by'] = 'better_bound'
        self.commit({'domains/toy/questions.json': json.dumps(register)})
        files = self._files()
        listed = files['questions.html']
        row = listed[listed.index('id="toy_tree_games"'):listed.
                     index('<li id="toy_old_games"')]
        self.assertRegex(
            _text(row), r'Lower bound 7/4 Lean, L1 Not graded \S+ Trees: a '
            'better bound Lean, L1 Incremental 2026-11-23')
        self.assertIn('<span class="qbounds"></span>', row)
        self.assertIn(f'{figure_wording.BOUNDS_LEFT} Published',
                      _text(files['questions/toy_tree_games.html']))

    def test_a_model_shows_a_solution_under_its_question(self):
        self._add_challenge(sealed=True)
        solved = {
            'id': 'tree_lower_7_over_4',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound.',
            'trust_level': 'L1',
            'status': 'verified',
            'solves': {
                'challenge': _UNIT,
                'side': 'lower',
                'value': '7/4'
            },
        }
        self.commit(
            {'results/tree_lower_7_over_4/result.json': json.dumps(solved)})
        page = self._files()['models/toy.html']
        shown = _text(page)
        self.assertIn(
            '3 listed: 2 open (1 with bounds moved, 1 with no solution yet), '
            f'1 superseded · 1 solution {wording.NOT_REVIEWED} 3 results on '
            'this model: 2 claims and 1 solution. Not verified yet: 1 claim.',
            shown)
        # Its line is the bound that it moved, with how it was checked and
        # that no review graded it, in place of the number of solutions.
        row = page[page.index('id="toy_tree_games"'):page.
                   index('<li id="toy_star_games"')]
        self.assertIn(
            'Q1 Tree games [?, ?] → [7/4, ?] Open Bounds moved Lower bound '
            f'7/4 Lean, L1 {chain_wording.NOT_GRADED} ', _text(row))
        self.assertIn('href="../results/tree_lower_7_over_4.html"', row)
        # The claims on no question are still apart.
        self.assertIn(f'{chain_wording.UNLISTED}: 3', shown)

    def test_the_lists_show_a_solution_as_they_show_a_claim(self):
        self._add_challenge(sealed=True)
        solved = {
            'id': 'tree_lower_7_over_4',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound.',
            'trust_level': 'L1',
            'status': 'verified',
            'solves': {
                'challenge': _UNIT,
                'side': 'lower',
                'value': '7/4'
            },
        }
        # Merged and not sealed yet: no check of it has passed.
        merged = {
            **solved, 'id': 'tree_lower_2',
            'status': 'candidate',
            'solves': {
                **solved['solves'], 'value': '2'
            }
        }
        self.commit({
            'results/tree_lower_7_over_4/result.json': json.dumps(solved),
            'results/tree_lower_2/result.json': json.dumps(merged),
        })
        files = self._files()
        listed = _text(files['results.html'])
        # The list of results has the solutions after the claims, and counts
        # what the overview counts.
        self.assertIn(
            'Results 3 results: 2 claims and 1 solution. Not verified yet: 1 '
            f'claim and 1 solution. {wording.RESULTS_NOTE} Incremental: 1',
            listed)
        self.assertRegex(
            listed, f'{wording.SOLUTIONS}: 2 {wording.SOLUTIONS_NOTE} '
            f'{wording.SOLUTIONS_LINK} tree_lower_2 {wording.NOT_VERIFIED} '
            r'Not graded \S+ Q1 · Tree games: lower bound 7/4 Lean, L1 Not '
            r'graded \S+ Rejected: 1')
        self.assertIn('id="solutions"', files['results.html'])
        overview = _text(files['index.html'])
        self.assertIn(
            '3 results proved in Lean 2 claims (1 incremental, 1 known) · 1 '
            'solution', overview)
        self.assertRegex(
            overview, f'{wording.LATEST_SOLVED} tree_lower_2 '
            f'{wording.NOT_VERIFIED} Not graded \\S+ Q1 · Tree games: lower '
            'bound 7/4 Lean, L1 Not graded')
        # The list of questions has under the question what the page of its
        # model has.
        self.assertIn(
            'Q1 Tree games [?, ?] → [7/4, ?] Open Bounds moved Lower bound '
            '7/4 Lean, L1 Not graded', _text(files['questions.html']))

    def test_what_was_searched_and_reported_runs_are_shown_as_such(self):
        self._add_challenge(sealed=True)
        run_id = '20261205T100000Z-solver-claude-code-1a2b'
        solved = {
            'id': 'tree_lower_7_over_4',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound.',
            'trust_level': 'L1',
            'status': 'candidate',
            'solves': {
                'challenge': _UNIT,
                'side': 'lower',
                'value': '7/4'
            },
        }
        lines = [
            searched.entry(_UNIT, 'lower', run_id, 'n <= 6; exhaustive; none'),
            searched.entry('toy@other', 'lower', run_id, 'not this one'),
        ]
        paper = paper_runs_test.record()
        paper['searched'] = [
            searched.entry(_UNIT, 'upper', unit_runs_test.RESEARCH,
                           'trees of depth 3; by hand; nothing below 2'),
            lines[0],
        ]
        self.commit({
            'results/tree_lower_7_over_4/result.json':
                json.dumps(solved),
            'results/tree_lower_7_over_4/runs.json':
                unit_runs.dump([unit_runs_test.entry(run_id, round=None)]),
            'results/tree_lower_7_over_4/searched.json':
                searched.dump(lines),
            'domains/toy/paper_runs/toy-1202-1000.json':
                paper_runs.dump(paper),
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        self.assertEqual(entry['challenge']['searched'], [{
            'side': 'lower',
            'text': 'n <= 6; exhaustive; none',
            'run': run_id,
            'result': 'tree_lower_7_over_4',
            'paper': None,
            'verified': False,
        }, {
            'side': 'upper',
            'text': 'trees of depth 3; by hand; nothing below 2',
            'run': unit_runs_test.RESEARCH,
            'result': None,
            'paper': 'paper/toy-1202-1000',
            'verified': False,
        }])
        card = files['q/1.md']
        self.assertIn(f'\n## {wording.SEARCHED}\n\n{wording.SEARCHED_LEAD}',
                      card)
        self.assertIn(
            f'*   lower: n <= 6; exhaustive; none (run {run_id}, with the '
            f'solution {wording.pages_url()}results/tree_lower_7_over_4.html'
            ')\n', card)
        self.assertIn('in the record of paper/toy-1202-1000)', card)
        self.assertNotIn('not this one', card)
        page = _text(files['questions/toy_tree_games.html'])
        self.assertIn(wording.SEARCHED_BADGE, page)
        self.assertIn('upper: trees of depth 3; by hand; nothing below 2', page)
        result = _text(files['results/tree_lower_7_over_4.html'])
        self.assertIn(wording.RUNS_OF_SOLUTION.split('"', 1)[0].strip(), result)
        self.assertNotIn(wording.RUNS_OF_RESULT.split(',', 1)[0], result)

    def test_a_reduction_is_shown_with_its_hypothesis(self):
        self._add_challenge(sealed=True)
        reduction = {
            'id': 'tree_lower_2_assuming_big_conjecture',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound under a hypothesis.',
            'trust_level': 'L1',
            'status': 'verified',
            'solves': {
                'challenge': _UNIT,
                'side': 'lower',
                'value': '2',
                'assuming': 'toy@big_conjecture'
            },
        }
        self.commit({
            'results/tree_lower_2_assuming_big_conjecture/result.json':
                json.dumps(reduction),
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        self.assertEqual(entry['challenge']['history'][-1]['assuming'],
                         'toy@big_conjecture')
        self.assertIn('lower 2, assuming the conjecture toy@big_conjecture:',
                      files['q/1.md'])
        self.assertIn(
            f'{wording.BOUND_UNKNOWN}, lower 2 '
            'tree_lower_2_assuming_big_conjecture assuming the conjecture '
            'toy@big_conjecture; trust level L1',
            _text(files['questions/toy_tree_games.html']))

    def test_a_challenge_that_does_not_have_its_form_is_shown_as_such(self):
        self.commit({
            'domains/toy/challenges/toy_tree_games.json': '{}',
            _CHALLENGE_LEAN: 'namespace X\n',
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        self.assertIsNone(entry['challenge']['kind'])
        self.assertEqual(entry['challenge']['definitions'], [])
        self.assertIn(wording.CARD_CHALLENGE_MALFORMED, files['q/1.md'])


if __name__ == '__main__':
    unittest.main()
