"""Tests for loopgt.pipelines.recheck with a scripted Reviewer."""

import json
import pathlib
import shutil
import unittest
from unittest import mock

from loopgt.pipelines import delivery
from loopgt.pipelines import recheck
from loopgt.records import sources
from tests import fake_repo

_RESULT = 'results/better_bound'
_SMITH = {
    'authors': ['A. Smith', 'B. Jones'],
    'title': 'Bounds on Ratios',
    'venue': 'Journal of Tests 1',
    'year': 2010,
    'doi': '10.1000/smith.2010',
    'arxiv': None,
    'links': ['https://doi.org/10.1000/smith.2010'],
    'read': 'abstract',
    'uses': [],
}
_LEE = {
    'authors': ['C. Lee'],
    'title': 'Efficient Fixed Points',
    'venue': 'Preprint',
    'year': 2012,
    'doi': None,
    'arxiv': '1201.00001',
    'links': ['https://arxiv.org/abs/1201.00001'],
    'read': 'none',
    'uses': [],
}
_SMITH_ENTRY = ('A. Smith and B. Jones, "Bounds on Ratios", Journal of Tests 1 '
                '(2010), DOI 10.1000/smith.2010.')
_LEE_ENTRY = 'C. Lee, "Efficient Fixed Points", arXiv:1201.00001 (2012).'
_CHALLENGE_DIR = 'domains/toy/challenges/worst_ratio'
_SMITH_FILE = 'notes/sources/toy/smith-jones-2010.pdf'
_LEE_FILE = 'notes/sources/toy/lee-2012.pdf'


def _recheck_text(verdict='CONSISTENT', read=(_SMITH_ENTRY,)):
    return ('The claim says Smith proves 2; the text, Theorem 1, proves 2.\n\n'
            '## Read in full\n\n' +
            ''.join(f'*   {entry}\n' for entry in read) +
            f'\nRECHECK: {verdict}\n')


class _Reviewer:
    """Plays the reviewer of a recheck.

    Attributes:
        calls: The roles it played, in order.
        prompts: Its prompts.
    """

    def __init__(self, text=None, during=None):
        self._text = _recheck_text() if text is None else text
        self._during = during
        self.calls = []
        self.prompts = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.calls.append(env['LOOPGT_ROLE'])
        self.prompts.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        if self._text:
            out = _RESULT + '/review_recheck.md'
            if env['LOOPGT_ROLE'] == 'setup_reviewer':
                out = _CHALLENGE_DIR + '/recheck_review_agent.md'
            (cwd / out).write_text(self._text)
        if self._during:
            self._during(cwd)
        return 0


class FileNameTest(unittest.TestCase):
    """The names of the texts."""

    def test_surnames_and_year(self):
        self.assertEqual(recheck.file_name(_SMITH, set()),
                         'smith-jones-2010.pdf')
        self.assertEqual(
            recheck.file_name(
                {
                    'authors': ['J. de Jong'],
                    'year': 2020,
                    'title': 'É'
                }, set()), 'de-jong-2020.pdf')

    def test_a_taken_name_takes_a_word_of_the_title_then_a_number(self):
        self.assertEqual(recheck.file_name(_SMITH, {'smith-jones-2010'}),
                         'smith-jones-2010-bounds.pdf')
        self.assertEqual(
            recheck.file_name(_SMITH,
                              {'smith-jones-2010', 'smith-jones-2010-bounds'}),
            'smith-jones-2010-2.pdf')


class IdentifiesTest(unittest.TestCase):
    """Which source the first pages of a PDF show."""

    def test_a_doi_anywhere(self):
        text = ('Some journal, doi:10.9999/other\n'
                'https://doi.org/10.1000/SMITH.2010.')
        self.assertTrue(recheck.identifies(text, _SMITH))

    def test_an_arxiv_id(self):
        self.assertTrue(recheck.identifies('arXiv:1201.00001v3 [math.OC]',
                                           _LEE))

    def test_a_title_with_an_author(self):
        text = 'Bounds on\nRatios\n\nAlice Smith\nUniversity'
        self.assertTrue(recheck.identifies(text, _SMITH))
        # A ligature as a PDF holds it.
        self.assertTrue(
            recheck.identifies('Efﬁcient Fixed Points\nC. Lee', {
                **_LEE, 'arxiv': None
            }))

    def test_a_title_without_its_authors_is_not_enough(self):
        self.assertFalse(
            recheck.identifies('Bounds on Ratios\nby someone else', _SMITH))
        self.assertFalse(recheck.identifies('Nothing here.', _SMITH))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RecheckTest(fake_repo.TestCase):
    """A claim whose Reviewer could not read two sources."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        fake_repo.write_claim(self.root)
        result = self.root / _RESULT
        result.mkdir(parents=True)
        record = json.loads(fake_repo.result_record('APPROVE'))
        record['unverified_sources'] = [_SMITH_ENTRY, _LEE_ENTRY]
        (result / 'result.json').write_text(json.dumps(record, indent=2))
        (result / 'sources.json').write_text(
            json.dumps({'sources': [_SMITH, _LEE]}, indent=2))
        (result / 'review.md'
        ).write_text('Fine.\n\nSIGNIFICANCE: INCREMENTAL\nVERDICT: APPROVE\n')
        fake_repo.init_git(self.root)

    def _recheck(self, agent, **options):
        return recheck.recheck(self.root,
                               'toy',
                               recheck.RecheckOptions(**options),
                               environ=fake_repo.ENVIRON,
                               executor=agent,
                               git_runner=fake_repo.git_runner,
                               reader=lambda path: path.read_text(),
                               log=lambda message: None)

    def _unverified(self):
        return json.loads((self.root / _RESULT /
                           'result.json').read_text())['unverified_sources']

    def test_the_list_without_texts_starts_no_run(self):
        agent = _Reviewer()
        outcome = self._recheck(agent)
        self.assertEqual([item.file for item in outcome.wanted],
                         [_SMITH_FILE, _LEE_FILE])
        self.assertEqual((outcome.checked, agent.calls), ((), []))

    def test_a_consistent_recheck_drops_what_it_read(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        agent = _Reviewer()
        outcome = self._recheck(agent, deliver=delivery.COMMIT)
        self.assertEqual(agent.calls, ['reviewer'])
        self.assertIn(_SMITH_FILE, agent.prompts[0])
        self.assertNotIn(_LEE_FILE, agent.prompts[0])
        (checked,) = outcome.checked
        self.assertEqual((checked.verdict, checked.read),
                         ('CONSISTENT', (_SMITH_ENTRY,)))
        self.assertEqual(self._unverified(), [_LEE_ENTRY])
        files = fake_repo.git(self.root, 'show', '--name-only', '--format=',
                              outcome.delivered[0].commits[0]).split()
        self.assertIn(f'{_RESULT}/review_recheck.md', files)
        self.assertIn(f'{_RESULT}/result.json', files)
        self.assertIn(f'{_RESULT}/runs.json', files)
        self.assertEqual(len(outcome.delivered), 1)
        self.assertTrue(outcome.delivered[0].branch.startswith('recheck/toy-'))
        self.assertNotIn('review.md', [pathlib.Path(f).name for f in files])

    def test_an_inconsistent_recheck_is_kept_for_a_person(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        outcome = self._recheck(_Reviewer(_recheck_text('INCONSISTENT')))
        self.assertEqual(outcome.checked[0].verdict, 'INCONSISTENT')
        self.assertEqual(self._unverified(), [_LEE_ENTRY])

    def test_a_run_that_changes_another_file_is_refused(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')

        def edit(root):
            (root / _RESULT / 'claim.md').write_text('Changed.\n')

        with self.assertRaisesRegex(recheck.RecheckError, 'claim.md'):
            self._recheck(_Reviewer(during=edit))
        self.assertEqual(self._unverified(), [_SMITH_ENTRY, _LEE_ENTRY])

    def test_the_task_puts_the_verdict_last(self):
        agent = _Reviewer()
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        self._recheck(agent)
        self.assertIn('The last line of the file, with nothing after it, is',
                      ' '.join(agent.prompts[0].split()))

    def test_a_recheck_that_replaces_a_committed_one(self):
        # A unit rechecked before: its recheck is a tracked file, which the
        # run changes, and nothing else.
        (self.root / _RESULT / 'review_recheck.md').write_text(_recheck_text())
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'An earlier recheck.')
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        outcome = self._recheck(_Reviewer(_recheck_text('INCONSISTENT')))
        self.assertEqual(outcome.checked[0].verdict, 'INCONSISTENT')

    def test_a_recheck_without_its_last_line_is_refused(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        with self.assertRaisesRegex(recheck.RecheckError, 'RECHECK'):
            self._recheck(_Reviewer('No verdict.\n'))

    def test_papers_are_found_by_what_they_show(self):
        papers = self.root.parent / f'{self.root.name}-papers'
        papers.mkdir()
        self.addCleanup(shutil.rmtree, papers)
        (papers / 'download (3).pdf').write_text('doi 10.1000/smith.2010')
        (papers / 'other.pdf').write_text('Nothing that is wanted.')
        (papers /
         'both.pdf').write_text('doi 10.1000/smith.2010 and arXiv:1201.00001')
        (papers / 'notes.txt').write_text('doi 10.1000/smith.2010')
        outcome = self._recheck(_Reviewer(), papers=str(papers))
        placement = outcome.placement
        self.assertEqual([file for _, file in placement.placed], [_SMITH_FILE])
        self.assertEqual(
            [pathlib.Path(pdf).name for pdf in placement.unmatched],
            ['other.pdf'])
        self.assertEqual(
            [pathlib.Path(pdf).name for pdf, _ in placement.ambiguous],
            ['both.pdf'])
        self.assertEqual(len(outcome.checked), 1)

    def test_the_model_wants_its_records_that_were_not_read(self):
        model = self.root / 'domains' / 'toy' / 'sources.json'
        model.write_text(json.dumps({'sources': [{**_SMITH, 'uses': None}]}))
        items = recheck.wanted(self.root, 'toy')
        self.assertEqual([(item.unit, item.kind, item.file) for item in items],
                         [('toy', recheck.MODEL, _SMITH_FILE),
                          ('better_bound', recheck.RESULT, _SMITH_FILE),
                          ('better_bound', recheck.RESULT, _LEE_FILE)])

    def _challenge(self):
        """Gives the toy domain a challenge whose review could not read Lee."""
        fake_repo.write_challenge(self.root)
        folder = self.root / _CHALLENGE_DIR
        folder.mkdir(parents=True, exist_ok=True)
        (folder / 'sources.json').write_text(
            json.dumps({'sources': [{
                **_LEE, 'uses': None
            }]}))
        (folder / 'unverified.json').write_text(
            sources.render_unverified([_LEE_ENTRY]))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'A challenge.')

    def test_a_challenge_is_rechecked_by_the_setup_reviewer(self):
        self._challenge()
        (self.root / _LEE_FILE).parent.mkdir(parents=True)
        (self.root / _LEE_FILE).write_text('text')
        agent = _Reviewer(_recheck_text(read=(_LEE_ENTRY,)))
        outcome = self._recheck(agent,
                                units=('toy@worst_ratio', 'better_bound'),
                                deliver=delivery.COMMIT)
        self.assertEqual(sorted(agent.calls), ['reviewer', 'setup_reviewer'])
        kinds = {item.unit: item.kind for item in outcome.checked}
        self.assertEqual(kinds['toy@worst_ratio'], recheck.CHALLENGE)
        listed = sources.read_unverified(
            (self.root / _CHALLENGE_DIR / 'unverified.json').read_text())
        self.assertEqual(listed, [])
        # A pull request that touches a result changes no challenge: two.
        self.assertEqual(len(outcome.delivered), 2)
        results, domain = outcome.delivered[0], outcome.delivered[1]
        record = json.loads(
            fake_repo.git(self.root, 'show',
                          f'{results.commits[0]}:{_RESULT}/result.json'))
        self.assertEqual(record['unverified_sources'], [_SMITH_ENTRY])
        self.assertTrue(results.branch.startswith('recheck/toy-'))
        self.assertTrue(domain.branch.startswith('recheck/toy-challenges-'))
        first = fake_repo.git(self.root, 'show', '--name-only', '--format=',
                              results.commits[0]).split()
        second = fake_repo.git(self.root, 'show', '--name-only', '--format=',
                               domain.commits[0]).split()
        self.assertTrue(all(path.startswith('results/') for path in first))
        self.assertIn(f'{_CHALLENGE_DIR}/unverified.json', second)
        self.assertTrue(all(path.startswith('domains/') for path in second))

    def test_a_read_list_whose_items_run_on_matches_its_sources(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        # As a reviewer wrapped it: the citation on two lines.
        text = ('Fine.\n\n## Read in full\n\n*   A. Smith and B. Jones, '
                '"Bounds on Ratios",\n    DOI 10.1000/smith.2010\n\n'
                'RECHECK: CONSISTENT\n')
        agent = _Reviewer(text)
        outcome = self._recheck(agent)
        self.assertEqual(outcome.checked[0].read, (_SMITH_ENTRY,))
        # The task names each source by its entry, which matches its record.
        self.assertIn(_SMITH_ENTRY, ' '.join(agent.prompts[0].split()))

    def test_without_pdftotext(self):
        with mock.patch.object(recheck.shutil, 'which', return_value=None):
            with self.assertRaisesRegex(recheck.RecheckError, 'poppler'):
                recheck.pdf_text(self.root / 'x.pdf')


if __name__ == '__main__':
    unittest.main()
