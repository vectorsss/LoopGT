"""Tests for loopgt.records.review_sources.

And what records a review.
"""

import json
import pathlib
import shutil
import tempfile
import unittest

from loopgt.records import review_sources
from loopgt.records import sources
from ci.gate import review_gate
from ci.gate import source_records
from tests import fake_repo
from tests import fake_research

_RESULT = fake_research.RESULT
_READ = fake_repo.source()
_UNREAD = fake_repo.source(title='Unread', read='abstract')
_NEW = fake_repo.source(title='New text',
                        authors=['C. Jones'],
                        doi='10.1145/77',
                        read='none')
_NEW_ENTRY = 'C. Jones, "New text", doi:10.1145/77. Not found.'


def _block(*records):
    return f'```json\n{json.dumps(list(records), indent=2)}\n```'


class GivenTest(unittest.TestCase):
    """Reading the records that a review gives."""

    def test_block(self):
        for text in (_block(_NEW), f'One source:\n\n{_block(_NEW)}\n\nEnd.',
                     _block(_NEW).replace('```json', '```'),
                     '    ' + _block(_NEW).replace('\n', '\n    ')):
            self.assertEqual(review_sources.given(text), [_NEW])

    def test_no_block(self):
        for text in (None, '', 'none', 'None.', '*   none'):
            self.assertEqual(review_sources.given(text), [])

    def test_anything_else_is_an_error(self):
        for text in ('```json\n{}\n```', '```json\n[1]\n```', '```json\n[\n```',
                     '```\n```'):
            with self.assertRaises(sources.SourcesError):
                review_sources.given(text)


class RecordTest(unittest.TestCase):
    """Recording the sources of a review."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.directory = pathlib.Path(temp_dir.name) / 'claim'
        fake_repo.write_sources(self.directory, _READ, _UNREAD)

    def _records(self):
        return sources.parse((self.directory / 'sources.json').read_text())

    def _record(self, section, *found, listed=()):
        return review_sources.record(self.directory, section, listed, found)

    def test_a_listed_source_needs_no_record_of_the_review(self):
        recorded = self._record('none', 'A. Smith, Unread (2010).')
        self.assertEqual(recorded.unverified, ['A. Smith, Unread (2010).'])
        self.assertFalse(recorded.appended)
        self.assertEqual(recorded.problems, ())

    def test_the_sources_of_the_review_replace_those_listed(self):
        for found in ((), ('A. Smith, Unread (2010).',)):
            recorded = self._record('none', *found, listed=['Earlier.'])
            self.assertEqual(recorded.unverified, list(found))
            self.assertEqual(recorded.problems, ())

    def test_a_review_that_does_not_say_keeps_those_listed(self):
        listed = ['Earlier.', 'earlier', 'A. Smith, Unread (2010).']
        recorded = review_sources.record(self.directory, None, listed, None)
        self.assertEqual(recorded.unverified, listed)

    def test_a_new_source_gets_its_record(self):
        recorded = self._record(_block(_NEW), _NEW_ENTRY, listed=['Earlier.'])
        self.assertEqual(recorded.unverified, [_NEW_ENTRY])
        self.assertTrue(recorded.appended)
        self.assertEqual(recorded.problems, ())
        self.assertEqual(self._records(), [_READ, _UNREAD, _NEW])
        self.assertTrue(
            sources.appends_unread([_READ, _UNREAD], self._records()))
        self.assertEqual(
            sources.unverified_problems([_NEW_ENTRY], self._records()), [])

    def test_a_source_that_only_the_researcher_read_is_unverified(self):
        recorded = self._record(None, 'A. Smith, A bound (2010).')
        self.assertEqual(recorded.unverified, ['A. Smith, A bound (2010).'])
        self.assertFalse(recorded.appended)
        self.assertEqual(recorded.problems, ())
        self.assertEqual(
            sources.unverified_problems(recorded.unverified, self._records()),
            [])

    def test_a_source_without_a_record_stays_unverified(self):
        recorded = self._record(None, _NEW_ENTRY)
        self.assertEqual(recorded.unverified, [_NEW_ENTRY])
        self.assertEqual(
            len(sources.unverified_problems([_NEW_ENTRY], self._records())), 1)

    def test_a_source_that_has_a_record_gets_no_second_one(self):
        for record in (_UNREAD, {**_NEW, 'title': 'Other', 'read': 'abstract'}):
            self._record(_block(_NEW))
            recorded = self._record(_block(record))
            self.assertFalse(recorded.appended)
            self.assertEqual(recorded.problems, ())

    def test_records_that_cannot_be_appended_are_problems(self):
        for record, words in (({
                **_NEW, 'read': 'full'
        }, 'it was read in full'), ({
                **_NEW, 'links': []
        }, '"links" is empty'), ({
                **_NEW, 'doi': 'x'
        }, '"doi" must be'), ({}, 'lacks "authors"')):
            with self.subTest(words=words):
                recorded = self._record(_block(record), _NEW_ENTRY)
                self.assertFalse(recorded.appended)
                self.assertTrue(
                    any(words in problem for problem in recorded.problems),
                    recorded.problems)
                self.assertEqual(recorded.unverified, [_NEW_ENTRY])
                self.assertEqual(self._records(), [_READ, _UNREAD])

    def test_unreadable_block_is_a_problem(self):
        recorded = self._record('```json\n[\n```', _NEW_ENTRY)
        self.assertEqual(len(recorded.problems), 1)
        self.assertIn('claim: the review\'s section "Source records": not JSON',
                      recorded.problems[0])
        self.assertEqual(recorded.unverified, [_NEW_ENTRY])

    def test_missing_or_unreadable_file_is_a_problem(self):
        path = self.directory / 'sources.json'
        for text, words in ((None, 'is missing'), ('[]', 'must be an object')):
            path.unlink(missing_ok=True)
            if text is not None:
                path.write_text(text)
            recorded = self._record(_block(_NEW),
                                    _NEW_ENTRY,
                                    listed=['Earlier'])
            self.assertEqual(recorded.unverified, [_NEW_ENTRY])
            self.assertEqual(len(recorded.problems), 1)
            self.assertIn(words, recorded.problems[0])
            self.assertEqual(path.exists(), text is not None)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RoundTest(fake_research.TestCase):
    """A round whose Reviewer could not read sources."""

    _BODY = ('## Unverified sources\n\n'
             f'*   {_NEW_ENTRY}\n    *   Confidence: high.\n'
             '*   A. Smith, "A bound" (2010).\n\n'
             f'## Source records\n\n{_block(_NEW)}')

    def _git(self, *args):
        return fake_repo.git(self.root, *args)

    def _gate(self):
        base, head = self._git('rev-parse', 'main', 'HEAD').split()
        # The claim of fake_repo is not declared in the claim's namespace.
        problems = [
            problem for problem in review_gate.check(
                self.root, base, head, strict=True).problems
            if 'namespace' not in problem
        ]
        return problems + source_records.check(
            self.root, base, head, strict=True).problems

    def _result(self, name):
        return (self.root / _RESULT / name).read_text()

    def _unverified(self):
        return json.loads(self._result('result.json'))['unverified_sources']

    def _amend(self, entries):
        """Puts entries into the result.json of the Researcher's commit."""
        record = json.loads(self._result('result.json'))
        record['unverified_sources'] = entries
        (self.root / _RESULT / 'result.json').write_text(json.dumps(record))
        self._git('commit', '-q', '-a', '--amend', '--no-edit')

    def _research_lists(self, root):
        """A Researcher that lists two sources, with a third one's record."""
        fake_repo.write_sources(
            root / _RESULT,
            *(fake_repo.source(authors=[author], title=year, read='none')
              for author, year in (('Jones', '2009'), ('Smith', '2010'),
                                   ('Müller', '2011'))))
        self._amend(['Jones (2009)', 'Smith (2010).'])

    def _research_keeps(self, root):
        """A later Researcher, which keeps the entries of the last review."""
        del root  # Unused.
        last = self._git('show', f'HEAD^:{_RESULT}/result.json')
        self._amend(json.loads(last)['unverified_sources'])

    def test_the_review_replaces_the_list_of_the_researcher(self):
        outcome = self.research_one(
            fake_research.ScriptedResearcher(
                during_research=self._research_lists,
                review_body='## Unverified sources\n\n*   SMITH, “2010”\n'
                '*   Müller (2011).\n    *   Confidence: high.\n'
                '*   Smith (2010).\n'))
        self.assertEqual(outcome.problems, ())
        # The Reviewer read Jones, and lists Smith twice, in its own words.
        self.assertEqual(self._unverified(),
                         ['SMITH, “2010”', 'Müller (2011).'])
        text = self._result('result.json')
        self.assertIn('Müller', text)
        self.assertTrue(text.endswith('}\n'))
        self.assertTrue(
            self._result('summary.md').endswith(
                '*   Unverified sources:\n    *   SMITH, “2010”\n'
                '    *   Müller (2011).\n'))

    def test_a_reviewer_who_read_everything_empties_the_list(self):
        outcome = self.research_one(
            fake_research.ScriptedResearcher(
                during_research=self._research_lists))
        self.assertEqual(outcome.problems, ())
        self.assertEqual(self._unverified(), [])
        self.assertIn('*   Unverified sources: none.\n',
                      self._result('summary.md'))

    def test_a_review_that_does_not_say_drops_nothing(self):
        for body in ('Looks right.',
                     '## Unverified sources\n\n## Suggestions\n\nnone'):
            with self.subTest(body=body):
                outcome = self.research_one(
                    fake_research.ScriptedResearcher(
                        during_research=self._research_lists, review_body=body))
                self.assertEqual(len(outcome.problems), 1, outcome.problems)
                self.assertIn('no section "Unverified sources", or an empty',
                              outcome.problems[0])
                self.assertEqual(self._unverified(),
                                 ['Jones (2009)', 'Smith (2010).'])

    def test_a_later_review_replaces_the_list_of_an_earlier_one(self):
        self.research_one(
            fake_research.ScriptedResearcher(
                'REVISE',
                during_research=self._research_lists,
                review_body='## Unverified sources\n\n*   Smith (2010).\n'
                '*   Müller (2011).\n'))
        outcome = self.research_one(
            fake_research.ScriptedResearcher(
                'APPROVE',
                during_research=self._research_keeps,
                review_body='## Unverified sources\n\n*   Müller (2011).\n'))
        self.assertEqual(outcome.problems, ())
        # The Researcher kept both, and this Reviewer read Smith.
        research = json.loads(self._git('show', f'HEAD^:{_RESULT}/result.json'))
        self.assertEqual(research['unverified_sources'],
                         ['Smith (2010).', 'Müller (2011).'])
        self.assertEqual(self._unverified(), ['Müller (2011).'])
        self.assertEqual(self._gate(), [])

    def test_the_record_of_a_dropped_entry_stays(self):
        self.research_one(
            fake_research.ScriptedResearcher('REVISE', review_body=self._BODY))
        outcome = self.research_one(
            fake_research.ScriptedResearcher(
                'APPROVE', during_research=self._research_keeps))
        self.assertEqual(outcome.problems, ())
        self.assertEqual(self._unverified(), [])
        self.assertEqual(sources.parse(self._result('sources.json')),
                         [_READ, _NEW])
        self.assertEqual(self._gate(), [])

    def test_the_review_commit_records_them_and_passes_the_gate(self):
        outcome = self.research_one(
            fake_research.ScriptedResearcher('APPROVE', review_body=self._BODY))
        self.assertEqual(outcome.problems, ())
        self.assertIsNone(outcome.waiting)
        self.assertEqual([
            name for name in self._git('diff', '--name-only', 'HEAD^', 'HEAD').
            splitlines() if '/runs/' not in name
        ], [
            f'{_RESULT}/{name}'
            for name in ('result.json', 'review.md', 'review_refutation.md',
                         'runs.json', 'sources.json', 'summary.md')
        ])
        self.assertEqual(sources.parse(self._result('sources.json')),
                         [_READ, _NEW])
        self.assertEqual(self._unverified(),
                         [_NEW_ENTRY, 'A. Smith, "A bound" (2010).'])
        self.assertIn(
            f'    *   {_NEW_ENTRY}\n    *   A. Smith, "A bound" (2010).\n',
            self._result('summary.md'))
        self.assertEqual(self._gate(), [])

    def test_a_later_round_keeps_them(self):
        agent = fake_research.ScriptedResearcher(reviews=[
            ('REVISE', 'INCREMENTAL'), ('APPROVE', 'INCREMENTAL')
        ],
                                                 review_body=self._BODY)
        self.research_one(agent)
        outcome = self.research_one(agent)
        self.assertEqual(outcome.problems, ())
        self.assertEqual(sources.parse(self._result('sources.json')),
                         [_READ, _NEW])
        self.assertEqual(self._gate(), [])

    def test_a_subsection_named_like_the_records_is_passed_over(self):
        body = ('## Soundness\n\n### Source records\n\nBoth are right.\n\n' +
                self._BODY)
        outcome = self.research_one(
            fake_research.ScriptedResearcher('APPROVE', review_body=body))
        self.assertEqual(outcome.problems, ())
        self.assertEqual(sources.parse(self._result('sources.json')),
                         [_READ, _NEW])
        self.assertEqual(self._gate(), [])

    def test_a_source_without_a_record_is_a_problem(self):
        body = self._BODY.partition('## Source records')[0]
        outcome = self.research_one(
            fake_research.ScriptedResearcher('APPROVE', review_body=body))
        self.assertEqual(len(outcome.problems), 1, outcome.problems)
        self.assertIn('no record for the unverified source',
                      outcome.problems[0])


if __name__ == '__main__':
    unittest.main()
