"""Tests of what the site shows of a sealed result's recheck and
correction, of the runs published and the files changed after its seal, and
of the recheck of a model and of a challenge."""

import json
import re
import unittest

from loopgt.records import run_files
from loopgt.records import unit_runs
from loopgt.website import build
from loopgt.website import history
from loopgt.website import wording
from tests import fake_repo
from tests import website_fixture as fixture
from tests.records import unit_runs_test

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


class PublishedRunsTest(fixture.SiteTestCase):
    """The records of runs that a commit publishes after the seal."""

    _DIR = 'results/better_bound'
    _SOLVERS = ('20261207T090000Z-solver-claude-code-0a1b',
                '20261207T090000Z-solver-codex-2c3d')
    _CHANGED = wording.EVENT_AFTER.split('{', maxsplit=1)[0]

    def _publish(self, *runs: str) -> dict[str, str]:
        """Returns the files of a commit that publishes runs: their entries
        in the record of runs and the files of each."""
        record = self.root / self._DIR / unit_runs.FILE_NAME
        entries = unit_runs.parse(record.read_text(encoding='utf-8'))
        files = {
            f'{self._DIR}/{unit_runs.FILE_NAME}':
                unit_runs.dump(entries +
                               [unit_runs_test.entry(run) for run in runs])
        }
        for run in runs:
            texts = {
                run_files.RECORD_NAME:
                    json.dumps(unit_runs_test.run_record(run)),
                run_files.PROMPT_NAME:
                    'Solve it.\n',
                run_files.OUTPUT_NAME:
                    'Solved.\n',
            }
            for name, content in texts.items():
                files[run_files.path(self._DIR, run, name)] = content
        return files

    def _history(self) -> str:
        """Returns the text of the result's page."""
        return _text(build.files(self.corpus())[_RESULT])

    def test_published_runs_are_counted_and_their_files_not_named(self):
        self.commit(self._publish(*self._SOLVERS))
        found = self.corpus()
        shown = found.result('better_bound')
        self.assertEqual(shown.last(history.PUBLISHED).number, 2)
        self.assertIsNone(shown.last(history.CHANGED))
        # Like every event after the seal, it stays on the result's page.
        self.assertFalse([
            event for event in found.events if event.kind in history.AFTER_SEAL
        ])
        text = self._history()
        self.assertIn('After the seal, the records of 2 runs were published.',
                      text)
        self.assertNotIn(self._CHANGED, text)

    def test_what_else_the_commit_changes_is_named(self):
        files = self._publish(self._SOLVERS[0])
        files[f'{self._DIR}/evidence.md'] = 'More evidence.\n'
        self.commit(files)
        shown = self.corpus().result('better_bound')
        self.assertEqual(shown.last(history.CHANGED).details, ('evidence.md',))
        self.assertEqual(shown.last(history.PUBLISHED).number, 1)
        text = self._history()
        self.assertIn(f'{self._CHANGED}evidence.md.', text)
        self.assertIn('After the seal, the records of 1 run were published.',
                      text)

    def test_a_published_file_that_changes_is_named(self):
        # The fixture published this run with its review, before the seal.
        changed = f'{run_files.DIR_NAME}/{fixture.REVIEW_RUN}/output.txt'
        self.commit({f'{self._DIR}/{changed}': 'Approved, it says now.\n'})
        shown = self.corpus().result('better_bound')
        self.assertEqual(shown.last(history.CHANGED).details, (changed,))
        self.assertIsNone(shown.last(history.PUBLISHED))
        # So is the record of runs, if no run comes with it.
        self.commit({
            f'{self._DIR}/{unit_runs.FILE_NAME}':
                self._publish(self._SOLVERS[0])
                [f'{self._DIR}/{unit_runs.FILE_NAME}']
        })
        shown = self.corpus().result('better_bound')
        self.assertEqual(
            shown.last(history.CHANGED).details, (unit_runs.FILE_NAME,))
        self.assertIsNone(shown.last(history.PUBLISHED))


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
