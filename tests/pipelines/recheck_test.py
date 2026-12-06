"""Tests for loopgt.pipelines.recheck with a scripted Reviewer."""

import json
import pathlib
import shutil
import unittest
from unittest import mock

from loopgt.pipelines import delivery
from loopgt.pipelines import paper_record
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


def _recheck_text(verdict='CONSISTENT', read='1', finding=None):
    finding = finding or ('NONE' if verdict == 'CONSISTENT' else 'WORDING')
    return ('The claim says Smith proves 2; the text, Theorem 1, proves 2.\n\n'
            f'READ: {read}\nFINDING: {finding}\nRECHECK: {verdict}\n')


class _Reviewer:
    """Plays the reviewer of a recheck.

    Attributes:
        calls: The roles it played, in order.
        prompts: Its prompts.
    """

    def __init__(self, text=None, during=None, texts=None, roles=None):
        """Writes ``text`` on every call, or the next of ``texts``; only
        for the roles in ``roles``, if given."""
        self._texts = list(texts or ())
        self._text = _recheck_text() if text is None else text
        self._during = during
        self._roles = roles
        self.calls = []
        self.prompts = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        role = env['LOOPGT_ROLE']
        self.calls.append(role)
        self.prompts.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        text = self._texts.pop(0) if self._texts else self._text
        if text and (self._roles is None or role in self._roles):
            out = _RESULT + '/review_recheck.md'
            if role == 'setup_reviewer':
                out = _CHALLENGE_DIR + '/recheck_review_agent.md'
            (cwd / out).write_text(text)
        if self._during:
            self._during(cwd)
        return 0


class EndingTest(unittest.TestCase):
    """The three last lines of a recheck."""

    def test_the_numbers_the_finding_and_the_verdict(self):
        found = recheck.ending(
            'Text.\n\nREAD: 2, 1\nFINDING: WORDING\n'
            'RECHECK: INCONSISTENT\n', 2)
        self.assertEqual((found.read, found.finding, found.verdict),
                         ((1, 2), 'WORDING', 'INCONSISTENT'))

    def test_none_read(self):
        found = recheck.ending(
            'READ: none\nFINDING: NONE\n'
            'RECHECK: CONSISTENT', 1)
        self.assertEqual(found.read, ())

    def test_what_is_refused(self):
        for text in (
                'READ: 3\nFINDING: NONE\nRECHECK: CONSISTENT',
                'READ: 1\nFINDING: WORDING\nRECHECK: CONSISTENT',
                'READ: 1\nFINDING: NONE\nRECHECK: INCONSISTENT',
                'READ: 1\nRECHECK: CONSISTENT',
                'READ: 1\nFINDING: NONE\nRECHECK: CONSISTENT\nThanks.',
                'READ: Smith\nFINDING: NONE\nRECHECK: CONSISTENT',
        ):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    recheck.ending(text, 2)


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

        outcome = self._recheck(_Reviewer(during=edit))
        self.assertEqual(outcome.checked, ())
        self.assertEqual(len(outcome.refused), 1)
        unit, why = outcome.refused[0]
        self.assertEqual(unit, 'better_bound')
        self.assertIn('claim.md', why)
        self.assertEqual(self._unverified(), [_SMITH_ENTRY, _LEE_ENTRY])

    def test_the_task_numbers_the_sources_and_gives_the_end(self):
        agent = _Reviewer(_recheck_text(read='2'))
        for file in (_SMITH_FILE, _LEE_FILE):
            (self.root / file).parent.mkdir(parents=True, exist_ok=True)
            (self.root / file).write_text('text')
        outcome = self._recheck(agent)
        prompt = ' '.join(agent.prompts[0].split())
        self.assertIn(f'[1] {_SMITH_ENTRY}', prompt)
        self.assertIn(f'[2] {_LEE_ENTRY}', prompt)
        self.assertIn('The file ends with these three lines', prompt)
        # Only the second was read in full.
        self.assertEqual(outcome.checked[0].read, (_LEE_ENTRY,))
        self.assertEqual(self._unverified(), [_SMITH_ENTRY])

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

    def test_a_committed_recheck_is_not_taken_for_a_new_one(self):
        (self.root / _RESULT / 'review_recheck.md').write_text(_recheck_text())
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'An earlier recheck.')
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        # The run writes nothing where it should.
        outcome = self._recheck(_Reviewer(''))
        self.assertEqual(outcome.checked, ())
        self.assertIn('left no', outcome.refused[0][1])

    def test_a_recheck_that_ends_wrongly_is_mended_once(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        agent = _Reviewer(
            texts=['Fine.\n\nRECHECK: CONSISTENT\n',
                   _recheck_text()])
        outcome = self._recheck(agent, deliver=delivery.COMMIT)
        self.assertEqual(agent.calls, ['reviewer', 'reviewer'])
        self.assertIn('does not end as it must', agent.prompts[1])
        (checked,) = outcome.checked
        self.assertEqual(len(checked.run_ids), 2)
        self.assertEqual(self._unverified(), [_LEE_ENTRY])
        runs = json.loads((self.root / _RESULT / 'runs.json').read_text())
        self.assertEqual([run['run_id'] for run in runs['runs']],
                         list(checked.run_ids))

    def test_a_recheck_that_stays_wrong_is_refused(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        agent = _Reviewer('No verdict.\n')
        outcome = self._recheck(agent)
        self.assertEqual(agent.calls, ['reviewer', 'reviewer'])
        self.assertIn('does not end as it must', outcome.refused[0][1])

    def test_a_refused_unit_does_not_stop_the_others(self):
        self._challenge()
        (self.root / _LEE_FILE).parent.mkdir(parents=True)
        (self.root / _LEE_FILE).write_text('text')
        # The Setup Reviewer leaves nothing; the Reviewer its recheck.
        agent = _Reviewer(roles=('reviewer',))
        outcome = self._recheck(agent,
                                units=('toy@worst_ratio', 'better_bound'),
                                deliver=delivery.COMMIT)
        self.assertEqual([item.unit for item in outcome.checked],
                         ['better_bound'])
        self.assertEqual([unit for unit, _ in outcome.refused],
                         ['toy@worst_ratio'])
        self.assertEqual(len(outcome.delivered), 1)

    def test_a_kept_recheck_starts_no_agent(self):
        (self.root / _SMITH_FILE).parent.mkdir(parents=True)
        (self.root / _SMITH_FILE).write_text('text')
        first = self._recheck(_Reviewer()).checked[0]
        # As after a delivery that failed: the work tree is made clean again.
        fake_repo.git(self.root, 'checkout', '-q', '--', '.')
        fake_repo.git(self.root, 'clean', '-q', '-fd', 'results')
        agent = _Reviewer()
        again = self._recheck(agent, deliver=delivery.COMMIT).checked[0]
        self.assertEqual(agent.calls, [])
        self.assertTrue(again.reused)
        self.assertEqual(again.run_ids, first.run_ids)
        self.assertEqual(self._unverified(), [_LEE_ENTRY])
        # A text that changed asks for a new run.
        fake_repo.git(self.root, 'reset', '-q', '--hard', 'main')
        (self.root / _SMITH_FILE).write_text('another text')
        agent = _Reviewer()
        self._recheck(agent)
        self.assertEqual(agent.calls, ['reviewer'])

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
        agent = _Reviewer()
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

    def test_without_pdftotext(self):
        with mock.patch.object(recheck.shutil, 'which', return_value=None):
            with self.assertRaisesRegex(recheck.RecheckError, 'poppler'):
                recheck.pdf_text(self.root / 'x.pdf')


class TextsNeededTest(fake_repo.TestCase):
    """The report lists the texts that no agent read in full."""

    def test_each_text_with_its_file_and_the_command(self):
        fake_repo.write_domain(self.root)
        fake_repo.write_sources(self.root / 'domains' / 'toy',
                                fake_repo.source(read='abstract', uses=None))
        fake_repo.init_git(self.root)
        fake_repo.git(self.root, 'switch', '-q', '-c', 'paper/toy-1201-0000')
        needs = paper_record.report(
            self.root, delivery.Repository(self.root, fake_repo.git_runner),
            paper_record.State('paper/toy-1201-0000',
                               'toy')).split('## Needs a person')[1]
        self.assertIn('Texts that no agent could read in full', needs)
        self.assertIn(
            '`python -m loopgt recheck toy --papers <folder> '
            '--deliver pr`', needs)
        self.assertIn('`notes/sources/toy/smith-2010.pdf`: A. Smith, "A bound"',
                      needs)
        self.assertIn('(for `toy`)', needs)


if __name__ == '__main__':
    unittest.main()
