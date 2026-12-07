"""Tests of what the site shows of a sealed result's recheck and
correction, and of the recheck of a model and of a challenge."""

import json
import re
import unittest

from loopgt.website import build
from loopgt.website import history
from loopgt.website import wording
from tests import fake_repo
from tests import website_fixture as fixture

_RESULT = 'results/better_bound.html'


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class AfterSealTest(fixture.SiteTestCase):
    """A recheck and a correction of a sealed result."""

    _RUN = '20261207T085859Z-reviewer-claude-code-64f7'
    _OLDER = 'É. Épsilon, An older result'

    def _recheck(self, ending: str) -> str:
        result = 'results/better_bound'
        record = json.loads((self.root / result / 'result.json').read_text())
        record['unverified_sources'] = []
        return self.commit({
            f'{result}/result.json':
                json.dumps(record, indent=2),
            f'{result}/review_recheck.md':
                f'# Recheck\n\nIt reads the text.\n\n{ending}\n',
            f'{result}/runs/{self._RUN}/prompt.md':
                f'Recheck.\n\n[1] {self._OLDER}\n    Its text: notes/x.pdf\n',
        })

    def test_a_recheck_and_a_correction_show_on_the_page(self):
        result = 'results/better_bound'
        self._recheck('READ: 1\nFINDING: WORDING\nRECHECK: INCONSISTENT')
        self.commit({f'{result}/claim.md': 'The corrected claim.\n'})
        self.commit({
            f'{result}/review_correction.md':
                'It corrects.\n\nVERDICT: APPROVE\n'
        })
        found = self.corpus()
        shown = found.result('better_bound')
        rechecked = shown.last(history.RECHECKED)
        self.assertEqual(
            (rechecked.verdict, rechecked.grade, rechecked.details),
            ('INCONSISTENT', 'WORDING', (self._OLDER,)))
        self.assertEqual(shown.last(history.CORRECTED).verdict, 'APPROVE')
        # Only the result's own page tells what happened after the seal.
        self.assertFalse([
            event for event in found.events if event.kind in history.AFTER_SEAL
        ])
        page = build.files(self.corpus())[_RESULT]
        text = _text(page)
        outcome = wording.rechecked('INCONSISTENT', 'WORDING')
        self.assertIn(wording.EVENT_RECHECKED.format(outcome=outcome), text)
        self.assertIn('Read in full: 1 text.', text)
        self.assertIn(f'{wording.RECHECK} {outcome}', text)
        self.assertIn(f'{wording.CORRECTION} approved', text)
        self.assertIn(wording.READ_IN_RECHECK, text)
        self.assertIn(wording.FILES_CORRECTED, text)
        # The corrected claim as it is now, and as it was sealed.
        claim = f'{result}/claim.md'
        self.assertIn(wording.file_url(found.head.hash, claim), page)
        self.assertIn(wording.file_url(shown.sealed.commit, claim), page)
        self.assertIn(wording.corrected(wording.FILE_CLAIM), text)
        self.assertIn(wording.as_sealed(wording.FILE_CLAIM), text)

    def test_an_older_recheck_ends_with_its_verdict(self):
        self._recheck('RECHECK: CONSISTENT')
        shown = self.corpus().result('better_bound')
        rechecked = shown.last(history.RECHECKED)
        self.assertEqual(
            (rechecked.verdict, rechecked.grade, rechecked.details),
            ('CONSISTENT', None, ()))
        text = _text(build.files(self.corpus())[_RESULT])
        self.assertNotIn('Read in full:', text)
        self.assertNotIn(wording.READ_IN_RECHECK, text)
        # No approved correction: the files are the sealed ones.
        self.assertIn(wording.FILES_SEALED, text)
        self.assertNotIn(wording.corrected(wording.FILE_CLAIM), text)


class UnitRecheckTest(fixture.SiteTestCase):
    """The recheck of a model and of a challenge."""

    _ENDING = 'READ: 1, 2\nFINDING: NONE\nRECHECK: CONSISTENT'

    def _shown(self, page: str, file: str, day: str) -> None:
        """Checks that a page shows the recheck in ``file`` of that day."""
        text = _text(page)
        outcome = wording.rechecked('CONSISTENT', 'NONE')
        self.assertIn(
            f'{outcome}; read in full: 2 texts, {day} · '
            f'{wording.FILE_RECHECK}', text)
        self.assertIn(wording.file_url(self.corpus().head.hash, file), page)

    def test_the_recheck_of_a_model_shows_on_its_page(self):
        page = 'models/toy.html'
        self.assertNotIn(f'{wording.RECHECK}:',
                         _text(build.files(self.corpus())[page]))
        file = 'domains/toy/setup_recheck_agent.md'
        self.commit({file: f'# Recheck\n\nIt reads.\n\n{self._ENDING}\n'})
        found = self.corpus().model('toy').recheck
        self.assertEqual((found.file, found.verdict, found.finding, found.read),
                         (file, 'CONSISTENT', 'NONE', 2))
        self.assertRegex(found.on, r'^\d{4}-\d{2}-\d{2}$')
        self._shown(build.files(self.corpus())[page], file, found.on)

    def test_the_recheck_of_a_challenge_shows_on_its_question(self):
        fake_repo.write_challenge(
            self.root,
            question='toy_tree_games',
            record=fake_repo.challenge_record('toy_tree_games'))
        self.commit({})
        page = 'questions/toy_tree_games.html'
        self.assertNotIn(wording.FILE_RECHECK,
                         _text(build.files(self.corpus())[page]))
        file = ('domains/toy/challenges/toy_tree_games/'
                'recheck_review_agent.md')
        self.commit({file: f'It reads.\n\n{self._ENDING}\n'})
        question = [
            found for found in self.corpus().model('toy').questions
            if found.question_id == 'toy_tree_games'
        ][0]
        found = question.challenge.recheck
        self.assertEqual((found.file, found.verdict, found.read),
                         (file, 'CONSISTENT', 2))
        self._shown(build.files(self.corpus())[page], file, found.on)


if __name__ == '__main__':
    unittest.main()
