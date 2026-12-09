"""Tests of the site: informal results, proofs in natural language of what a
challenge asks."""

import fractions
import html
import json
import re

from loopgt.core import freeze
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import informal
from loopgt.records import ledger
from loopgt.records import solution_records
from loopgt.website import build
from loopgt.website import trust
from loopgt.website import wording
from tests import fake_repo
from tests import website_fixture as fixture
from tests.website import challenges_test

_QUESTION = 'toy_tree_games'
_UNIT = f'toy@{_QUESTION}'
_PAGE = f'questions/{_QUESTION}.html'
_APPROVED = {
    'review_verdict': 'APPROVE',
    'review_significance': 'INCREMENTAL',
    'research_run': fixture.RESEARCH_RUN,
    'review_run': fixture.REVIEW_RUN,
}


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    page = page.replace('<wbr>', '')
    return html.unescape(' '.join(re.sub(r'<[^>]*>', ' ', page).split()))


def _numbers(page: str) -> list[str]:
    """Returns the text of each box of numbers of the overview."""
    return [
        _text(box)
        for box in re.findall(r'<div class="number">.*?</div>', page, re.S)
    ]


def _value(number: str | None) -> fractions.Fraction | None:
    return None if number is None else fractions.Fraction(number)


class InformalTest(fixture.SiteTestCase):
    """A question with a sealed, calibrated challenge of two sides, and
    informal results of it."""

    def setUp(self):
        super().setUp()
        # A seal starts with ``freeze check``, which wants the review that
        # each seal names, with its digest, and ``frozen.lock``.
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
        record = fake_repo.challenge_record(_QUESTION)
        record['upper'] = {
            'predicate': 'LowersUpperBound',
            'type': 'Rat',
            'baseline': fake_repo.BASELINE,
        }
        record['calibration'] = fake_repo.calibration_record(
            _QUESTION, sides=['lower', 'upper'])
        fake_repo.write_challenge(self.root, question=_QUESTION, record=record)
        with fake_repo.at('2026-11-30T10:00:00+00:00'):
            seal.seal(self.root,
                      _UNIT,
                      challenges_test.review_run(self.root, _UNIT),
                      runner=fake_repo.lean_from_proved_file)
        self.commit({})

    def _add_informal(self, side: str, number: str | None, **fields) -> str:
        """Commits an informal result as the generator writes it, and
        returns its id."""
        where = ('toy', _QUESTION, side, _value(number))
        record = informal.record(self.root, *where)
        record.update(fields)
        folder = f'results/{record["id"]}'
        proposition = informal.expression(*where)
        self.commit({
            f'{folder}/result.json': json.dumps(record),
            f'{folder}/claim.md': informal.claim_text(self.root, *where),
            f'{folder}/proof.md':
                f'## Statement\n\n`{proposition}`\n\n## Lemma 1. All of it\n\n'
                '**Statement.** It holds.\n\n**Uses.** none.\n\n**Proof.** '
                'Clear.\n',
        })
        return record['id']

    def _add_solution(self, side: str, number: str) -> str:
        """Commits a verified solution of the challenge, and returns its
        claim."""
        claim = solutions.claim_name(_QUESTION, side, _value(number))
        solution = solutions.Solution('toy', claim, _QUESTION, side,
                                      _value(number))
        files = solution_records.texts(self.root, solution, {})
        name = f'results/{claim}/result.json'
        files[name] = json.dumps({
            **json.loads(files[name]), 'status': 'verified'
        })
        seals = json.loads((self.root / 'sealed.lock').read_text())
        seals['units'][f'toy:{claim}'] = {
            'kind': 'claim',
            'sealed_at': '2026-12-01T10:00:00+00:00',
            'files': {},
            'imports': {},
            'derived': {}
        }
        self.commit({**files, 'sealed.lock': json.dumps(seals)})
        return claim

    def _files(self) -> dict[str, str]:
        return build.files(self.corpus())

    def test_every_trust_level_has_words(self):
        self.assertEqual(set(trust.TRUST), set(ledger.TRUST_LEVELS))
        self.assertEqual(set(trust.TRUST), set(trust.TRUST_SHORT))
        self.assertEqual(trust.colour('L1'), 'green')
        self.assertEqual(trust.colour('L5'), 'amber')
        self.assertEqual(trust.colour(informal.TRUST_LEVEL), 'amber')
        self.assertEqual(trust.name('L9'), 'L9')
        # The runs of its prover are shown under the role's name.
        self.assertEqual(wording.RUN_ROLES['informal_prover'], trust.PROVER)

    def test_a_site_without_informal_results_says_nothing_of_them(self):
        for path, content in self._files().items():
            if path.endswith('.html'):
                self.assertNotIn(trust.SECTION, content, path)
                self.assertNotIn('class="informal', content, path)

    def test_its_page_says_that_lean_did_not_check_it(self):
        name = self._add_informal('upper', '3/2', **_APPROVED)
        self.assertEqual(
            ledger.validate(self.root,
                            self.corpus().result(name).record), [])
        page = self._files()[f'results/{name}.html']
        text = _text(page)
        self.assertIn(f'<span class="badge amber">{trust.TRUST["I"]}</span>',
                      page)
        self.assertIn(
            '<span class="badge amber">Checked by agents, not by Lean</span>',
            page)
        self.assertIn(wording.STATEMENT_LEVELS[seal.AGENT], text)
        self.assertNotIn(wording.NOT_VERIFIED, text)
        self.assertIn(trust.STATE_NOTES[informal.STANDING], text)
        self.assertIn('class="informal amber"', page)
        # The statement is the challenge's, with its question.
        self.assertIn('LoopGT.Toy.Challenges.ToyTreeGames.upper (3 / 2)', text)
        self.assertIn(f'href="../{_PAGE}"', page)
        self.assertIn(trust.CHALLENGE_FILE, text)
        # Who checked the proof is said apart from the review level.
        self.assertIn(f'{trust.CHECKED_BY} agents', text)
        self.assertIn(f'{trust.STATE} standing', text)
        self.assertIn(f'>{trust.PROOF_FILE}', page)
        self.assertIn(f'results/{name}/proof.md', page)
        # Its history says that a proof was written, not a claim proposed,
        # and by whom.
        self.assertIn(f'{trust.EVENT_WRITTEN} {trust.PROVER} on codex.', text)
        self.assertNotIn(wording.EVENT_PROPOSED, text)
        timeline = _text(self._files()['timeline.html'])
        title = self.corpus().result(name).record.title
        self.assertIn(f'Proof written: {title}', timeline)
        self.assertNotIn(f'Claim proposed: {title}', timeline)

    def test_it_is_kept_apart_from_the_claims(self):
        before = self._files()
        name = self._add_informal('upper', '3/2', **_APPROVED)
        files = self._files()
        listed = files['results.html']
        self.assertIn(f'{trust.SECTION}: 1', _text(listed))
        self.assertIn(trust.LIST_NOTE, _text(listed))
        # The graded claims are the same as before, and so are the counts
        # of the overview, but the last: it is one more result that no
        # person has reviewed.
        graded = re.compile(r'<h2>Incremental: \d+</h2>')
        self.assertEqual(graded.findall(listed),
                         graded.findall(before['results.html']))
        was = _numbers(before['index.html'])
        now = _numbers(files['index.html'])
        self.assertEqual(len(was), 5)
        self.assertEqual(now[:4], was[:4])
        self.assertEqual((was[4], now[4]),
                         (f'0 of 4 {wording.HUMAN_REVIEWED[1]} '
                          f'{wording.NOTHING_ELSE_FINAL}',
                          f'0 of 5 {wording.HUMAN_REVIEWED[1]} '
                          f'{wording.NOTHING_ELSE_FINAL}'))
        overview = _text(files['index.html'])
        self.assertIn(f'{trust.SECTION}: 1', overview)
        self.assertIn(
            '1 approved by the agents\' review; of these, 0 proved in Lean '
            'since and 0 contradicted by a proof in Lean since.', overview)
        latest = files['index.html']
        start = latest.index(wording.LATEST_CLAIMS)
        self.assertNotIn(name, latest[start:])
        self.assertNotIn(name, files['models/toy.html'])
        # Its question lists it below the picture of the bounds, which it
        # does not move.
        question = files[_PAGE]
        self.assertIn(f'{trust.SECTION}: 1', _text(question))
        self.assertIn(trust.SECTION_NOTE, _text(question))
        self.assertIn(f'results/{name}.html', question)
        self.assertIn('upper 3/2 · proof checked by agents', _text(question))
        self.assertEqual(
            json.loads(
                files['index.json'])['questions'][0]['challenge']['history'],
            json.loads(
                before['index.json'])['questions'][0]['challenge']['history'])

    def test_a_solution_in_lean_proves_it_or_contradicts_it(self):
        wrong = self._add_informal('upper', '3/2', **_APPROVED)
        right = self._add_informal('lower', '5/4', **_APPROVED)
        solved = self._add_solution('lower', '2')
        files = self._files()
        page = files[f'results/{wrong}.html']
        self.assertIn(
            '<span class="badge red">Contradicted by a proof in Lean</span>',
            page)
        self.assertIn('class="informal red"', page)
        self.assertIn('and wrong. Lean has since checked', _text(page))
        self.assertIn(f'href="{solved}.html"', page)
        self.assertIn(f'{trust.STATE} contradicted:', _text(page))
        page = files[f'results/{right}.html']
        self.assertIn('<span class="badge green">Proved in Lean since</span>',
                      page)
        self.assertIn('which proves what this result claims, or more',
                      _text(page))
        self.assertIn(
            '2 approved by the agents\' review; of these, 1 proved in Lean '
            'since and 1 contradicted by a proof in Lean since.',
            _text(files['index.html']))
        # Beside it, the other results of its question: the solution, and
        # the other informal result with its mark.
        self.assertIn('Other results on Q1', _text(page))
        self.assertIn(f'href="{solved}.html"', page)
        self.assertIn(
            f'href="{wrong}.html">Q1: an upper bound below the published '
            'one: 3/2, in natural language</a> <span class="badge amber">'
            f'{trust.TRUST_SHORT["I"]}</span>', page)

    def test_before_its_review_and_after_a_rejection(self):
        unchecked = self._add_informal('upper', '3/2')
        rejected = self._add_informal('lower',
                                      '5/4',
                                      status='rejected',
                                      **{
                                          **_APPROVED, 'review_verdict':
                                              'REJECT'
                                      })
        files = self._files()
        page = _text(files[f'results/{unchecked}.html'])
        self.assertIn('Not reviewed yet', page)
        self.assertIn(trust.STATE_NOTES[informal.UNCHECKED], page)
        self.assertIn(f'{trust.CHECKED_BY} {trust.NOBODY}', page)
        page = _text(files[f'results/{rejected}.html'])
        self.assertIn(wording.REJECTED, page)
        self.assertIn(trust.STATE_NOTES[informal.REJECTED], page)
        self.assertIn(
            '0 approved by the agents\' review; of these, 0 proved in Lean '
            'since and 0 contradicted by a proof in Lean since.',
            _text(files['index.html']))
        # The question lists both; the list of results has the rejected one
        # with the rejected results.
        self.assertIn(f'{trust.SECTION}: 2', _text(files[_PAGE]))
        self.assertIn(f'{trust.SECTION}: 1', _text(files['results.html']))

    def test_a_person_signs_the_proof_off(self):
        name = self._add_informal('upper',
                                  '3/2',
                                  human_signoff='A. Person, 2026-12-09',
                                  **_APPROVED)
        page = _text(self._files()[f'results/{name}.html'])
        self.assertIn(
            f'{trust.CHECKED_BY} agents; signed off by A. Person, 2026-12-09',
            page)
        # The challenge is at the level agent, so the result is no unit
        # that a human reviewed.
        self.assertNotIn(self.corpus().result(name).title,
                         self.corpus().human_units)
