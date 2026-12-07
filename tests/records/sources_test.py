"""Tests for loopgt.records.sources."""

import copy
import json
import pathlib
import tempfile
import unittest

from loopgt.records import sources
from tests import fake_repo

_ENTRY = ('B. Hao, C. Michini, Price of anarchy in paving matroid congestion '
          'games, ACM TEAC (2025), doi:10.1145/3787968 (published version)')


def _problems(record, result=True, complete=True):
    return sources.problems([record], result, complete)


class ParseTest(unittest.TestCase):
    """Reading a file."""

    def test_render_and_parse(self):
        records = [fake_repo.source(title='Über Schranken')]
        text = sources.render(records)
        self.assertIn('Über', text)
        self.assertTrue(text.endswith('}\n'))
        self.assertEqual(sources.parse(text), records)

    def test_what_is_not_a_list_of_records_is_refused(self):
        for text in ('', '[]', '{}', '{"sources": {}}', '{"sources": [1]}',
                     '{"sources": [], "x": 1}', '{"sources": [}',
                     '{"sources": [], "sources": []}',
                     '{"sources": [{"year": 1, "year": 2}]}',
                     '{"sources": ' + '[' * 100000, '9' * 5000):
            with self.subTest(text=text[:40]):
                with self.assertRaises(sources.SourcesError):
                    sources.parse(text)
                self.assertEqual(len(sources.file_problems(text, True, True)),
                                 1)


class ProblemsTest(unittest.TestCase):
    """The form and the completeness of records."""

    def test_complete_record(self):
        for fields in ({}, {
                'doi': '10.1016/S0165-1889(01)00053-7'
        }, {
                'arxiv': '1701.07614v1'
        }, {
                'arxiv': 'math.GT/0309136'
        }, {
                'arxiv': 'cs/0309136v2'
        }, {
                'note': 'Read in the preprint.'
        }, {
                'links': ['http://example.org/~x/a%20b.pdf?y=1', 'https://a.b']
        }):
            with self.subTest(fields=fields):
                self.assertEqual(_problems(fake_repo.source(**fields)), [])

    def test_a_model_has_no_uses(self):
        record = fake_repo.source()
        self.assertIn('unknown field "uses"', _problems(record, False)[0])
        del record['uses']
        self.assertEqual(_problems(record, False), [])
        self.assertIn('lacks "uses"', _problems(record)[0])

    def test_every_field_is_there(self):
        for field in ('authors', 'title', 'venue', 'year', 'doi', 'arxiv',
                      'links', 'read', 'uses'):
            record = fake_repo.source()
            del record[field]
            for complete in (True, False):
                found = _problems(record, complete=complete)
                self.assertEqual(len(found), 1, found)
                self.assertIn(f'lacks "{field}"', found[0])

    def test_unknown_field(self):
        self.assertIn('unknown field "pages"',
                      _problems(fake_repo.source(pages=3))[0])

    def test_malformed_fields(self):
        for field, value in (('authors', 'A. Smith'), ('authors', [
                'A. Smith', 'A. Smith'
        ]), ('authors', ['']), ('authors', [None]), ('title', ''), ('title',
                                                                    ' A bound'),
                             ('title', 'A\nbound'), ('title', 3), ('venue', []),
                             ('venue', ['x']), ('year', '2010'), ('year', True),
                             ('year', 10), ('year', 2010.0), ('doi', ''),
                             ('doi', '10.1145'), ('authors', None), ('links',
                                                                     None),
                             ('doi', []), ('doi', 'doi:10.1145/3787968'),
                             ('doi', 'https://doi.org/10.1145/3787968'),
                             ('doi', '10.1145/3787968.'), ('doi',
                                                           '10.1145/37 87968'),
                             ('arxiv', 'arXiv:1701.07614'), ('arxiv', '1701.7'),
                             ('arxiv', 'https://arxiv.org/abs/1701.07614'),
                             ('links', 'https://example.org'), ('links', [
                                 'example.org/x'
                             ]), ('links', ['ftp://example.org']), ('links', [
                                 'https://nohost'
                             ]), ('links',
                                  ['https://example.org/a b']), ('links', [
                                      'file:///x.y'
                                  ]), ('links', ['https://a.b', 'https://a.b'
                                                ]), ('links', ['https://[x.y']),
                             ('read', 'partly'), ('read', ['full']),
                             ('note', ''), ('note', None), ('uses',
                                                            {}), ('uses', [1])):
            with self.subTest(field=field, value=value):
                for complete in (True, False):
                    record = fake_repo.source(**{field: value})
                    self.assertTrue(_problems(record, complete=complete))

    def test_malformed_uses(self):
        for use, words in (({
                'role': 'baseline',
                'place': 'p',
                'value': None
        }, '"role" must be one of'), ({
                'role': None,
                'place': 'p',
                'value': None
        }, 'has no role'), ({
                'role': 'model',
                'place': 'p'
        }, 'lacks "value"'), ({
                'role': 'model',
                'place': 'p',
                'value': None,
                'x': 1
        }, 'unknown field "x"'), ({
                'role': 'model',
                'place': '',
                'value': None
        }, '"place" must be')):
            with self.subTest(use=use):
                found = _problems(fake_repo.source(uses=[use]))
                self.assertTrue(any(words in problem for problem in found),
                                found)

    def test_a_use_occurs_once(self):
        use = fake_repo.source()['uses'][0]
        self.assertIn('occurs twice',
                      _problems(fake_repo.source(uses=[use, dict(use)]))[0])

    def test_what_the_result_does_with_a_use_makes_no_other_use(self):
        use = fake_repo.source()['uses'][0]
        self.assertIn(
            'occurs twice',
            _problems(
                fake_repo.source(uses=[use, {
                    **use, 'improved_to': '> 2'
                }]))[0])

    def test_outcomes(self):
        for use in ({
                'role': 'lower_bound',
                'place': 'p',
                'value': '13/9',
                'improved_to': '> 59/40'
        }, {
                'role': 'upper_bound',
                'place': 'p',
                'value': '2',
                'improved_to': '< 2'
        }, {
                'role': 'poses_question',
                'place': 'p',
                'value': None,
                'answered': 'full'
        }, {
                'role': 'poses_question',
                'place': 'p',
                'value': None,
                'answered': 'part'
        }):
            with self.subTest(use=use):
                self.assertEqual(_problems(fake_repo.source(uses=[use])), [])

    def test_malformed_outcomes(self):
        for role, value, outcome, words in (
            ('lower_bound', '1', {
                'improved_to': None
            }, '"improved_to" must be one line of text, or left out'),
            ('lower_bound', '1', {
                'improved_to': ''
            }, '"improved_to" must be one line of text, or left out'),
            ('lower_bound', '1', {
                'improved_to': 2
            }, '"improved_to" must be one line of text, or left out'),
            ('lower_bound', '1', {
                'improved_to': '1'
            }, 'the same "improved_to" and "value"'),
            ('lower_bound', None, {
                'improved_to': '2'
            }, 'no "value" that it improves'),
            ('model', None, {
                'improved_to': '2'
            }, 'which only lower_bound and upper_bound can have'),
            (['lower_bound'], None, {
                'improved_to': '2'
            }, '"role" must be one of'),
            ('poses_question', None, {
                'answered': None
            }, '"answered" must be one of full, part, or left out'),
            ('poses_question', None, {
                'answered': True
            }, '"answered" must be one of full, part, or left out'),
            ('poses_question', None, {
                'answered': 'partly'
            }, '"answered" must be one of full, part, or left out'),
            ('upper_bound', '1', {
                'answered': 'full'
            }, 'which only poses_question can have'),
        ):
            use = {'role': role, 'place': 'p', 'value': value, **outcome}
            with self.subTest(use=use):
                for complete in (True, False):
                    found = _problems(fake_repo.source(uses=[use]),
                                      complete=complete)
                    self.assertTrue(any(words in problem for problem in found),
                                    found)

    def test_a_source_without_a_use_says_why_it_is_cited(self):
        self.assertIn('must say why', _problems(fake_repo.source(uses=[]))[0])
        self.assertEqual(
            _problems(fake_repo.source(uses=[], note='Another class.')), [])

    def test_empty_fields_are_refused_only_in_a_complete_record(self):
        for field, value in (('authors', []), ('title', None), ('venue', None),
                             ('year', None), ('links', []), ('read', None)):
            record = fake_repo.source(**{field: value})
            self.assertEqual(_problems(record, complete=False), [])
            found = _problems(record)
            self.assertEqual(len(found), 1, found)
            self.assertIn(f'"{field}" is empty', found[0])
            self.assertEqual(sources.empty_fields(record), [field])

    def test_a_bound_needs_its_value_and_every_use_its_place(self):
        record = fake_repo.source(uses=[{
            'role': 'upper_bound',
            'place': None,
            'value': None
        }])
        self.assertEqual(sources.empty_fields(record),
                         ['uses.place', 'uses.value'])
        self.assertEqual(_problems(record, complete=False), [])
        record['uses'][0].update(role='model', place='Section 2')
        self.assertEqual(_problems(record), [])

    def test_a_source_that_contains_the_result_says_which_part(self):
        record = fake_repo.source(uses=[{
            'role': 'contains_result',
            'place': 'Section 5.6',
            'value': None
        }])
        self.assertEqual(sources.empty_fields(record), ['uses.value'])
        record['uses'][0]['value'] = 'the interior case with three players'
        self.assertEqual(_problems(record), [])

    def test_a_doi_and_an_arxiv_id_are_optional(self):
        self.assertEqual(sources.empty_fields(fake_repo.source()), [])

    def test_no_source(self):
        self.assertEqual(sources.problems([], True, True), ['lists no source'])
        self.assertEqual(sources.problems([], True, False), [])

    def test_one_record_per_identifier(self):
        for field, first, second in (('doi', '10.1145/ABC', '10.1145/abc'),
                                     ('arxiv', '1701.07614', '1701.07614v1')):
            found = sources.problems([
                fake_repo.source(**{field: first}),
                fake_repo.source(**{field: second})
            ], True, True)
            self.assertEqual(len(found), 1, found)
            self.assertIn('source 1 has the', found[0])

    def test_message_names_the_source(self):
        self.assertTrue(
            _problems(fake_repo.source(
                read='x'))[0].startswith('source 1 ("A bound"): '))


class FullNamesTest(unittest.TestCase):
    """The full names of the authors."""

    def _problems(self, authors, names):
        return _problems(fake_repo.source(authors=authors, full_names=names))

    def test_names_that_fit(self):
        pairs = [
            ('G. Christodoulou', 'George Christodoulou'),
            ('E. Koutsoupias', None),
            ('J. de Jong', 'Jasper de Jong'),
            ('J. de Jong', 'Jasper De Jong'),
            ('É. Épsilon', 'Emile Epsilon'),
            ('V. Bilo', 'Vittorio Bilò'),
            ('N. Stier-Moses', 'Nicolás E. Stier-Moses'),
            ('J.-P. Serre', 'Jean-Pierre Serre'),
            ('J. H. Seaton', 'Jason Seaton'),
            ('Scott Barrett', 'Scott Barrett'),
        ]
        for author, name in pairs:
            with self.subTest(name=name):
                self.assertEqual(self._problems([author], [name]), [])
        self.assertEqual(
            self._problems(['G. Christodoulou', 'E. Koutsoupias'],
                           ['George Christodoulou', None]), [])

    def test_one_entry_per_author(self):
        for names in ([], ['Adam Smith', 'Bob Jones', 'Carl Wu'], ['Adam']):
            with self.subTest(names=names):
                found = self._problems(['A. Smith', 'B. Jones'], names)
                self.assertEqual(len(found), 1, found)
                self.assertIn('entries for 2 authors', found[0])

    def test_the_surname(self):
        for author, name in (('J. de Jong', 'Jasper Jong'), ('A. Smith',
                                                             'Adam Smyth'),
                             ('A. Smith', 'Smith Adam'), ('Scott Barrett',
                                                          'Scott Barret')):
            with self.subTest(name=name):
                found = self._problems([author], [name])
                self.assertEqual(len(found), 1, found)
                self.assertIn('does not end with the surname', found[0])

    def test_the_initial(self):
        for author, name in (('J. de Jong', 'Karl de Jong'),
                             ('A. Smith', 'Bob Smith'), ('A. Smith', 'Smith')):
            with self.subTest(name=name):
                found = self._problems([author], [name])
                self.assertEqual(len(found), 1, found)
                self.assertIn('does not start with the initial', found[0])

    def test_the_form(self):
        for names in ('Adam Smith', [''], [3], [' Adam Smith'], ['Adam\nSmith'],
                      None):
            with self.subTest(names=names):
                found = self._problems(['A. Smith'], names)
                self.assertEqual(len(found), 1, found)
                self.assertIn('"full_names" must be a list', found[0])

    def test_they_are_empty_until_they_are_filled(self):
        record = fake_repo.source(authors=['A. Smith', 'B. Jones'])
        empty = {**record, 'full_names': [None, None]}
        half = {**record, 'full_names': ['Adam Smith', None]}
        full = {**record, 'full_names': ['Adam Smith', 'Bob Jones']}
        other = {**record, 'full_names': ['Alan Smith', 'Bob Jones']}
        for before, after, grows in ((record, empty, True),
                                     (record, full, True), (empty, half, True),
                                     (half, full, True), (full, other, False),
                                     (half, empty, False), (full, record,
                                                            False)):
            with self.subTest(before=before.get('full_names'),
                              after=after.get('full_names')):
                self.assertEqual(sources.only_adds([before], [after]), grows)


class UnverifiedTest(unittest.TestCase):
    """Entries of unverified_sources against the records."""

    _PUBLISHED = fake_repo.source(
        authors=['B. Hao', 'C. Michini'],
        title='Price of anarchy in paving matroid congestion games',
        doi='10.1145/3787968',
        read='none')
    _PREPRINT = {**_PUBLISHED, 'doi': None, 'read': 'full'}

    def test_the_doi_decides(self):
        self.assertTrue(sources.matches(_ENTRY, self._PUBLISHED))
        self.assertFalse(sources.matches(_ENTRY, self._PREPRINT))
        self.assertTrue(
            sources.matches('doi:10.1109/cdc57313.2025.1',
                            fake_repo.source(doi='10.1109/CDC57313.2025.1')))

    def test_the_arxiv_id_decides_without_a_doi(self):
        for entry in ('A. Smith, arXiv:1701.07614v2', 'arXiv 1701.07614',
                      'https://arxiv.org/abs/1701.07614',
                      'https://arxiv.org/pdf/1701.07614v1'):
            self.assertTrue(
                sources.matches(entry, fake_repo.source(arxiv='1701.07614v1')),
                entry)
            self.assertFalse(
                sources.matches(entry, fake_repo.source(arxiv='1701.07615')))
            self.assertFalse(sources.matches(entry, fake_repo.source()))

    def test_the_title_and_an_author_decide_otherwise(self):
        for entry, expected in (
            ('A. Smith, “A Bound”, Journal of Bounds (2010)',
             True), ('Smith, A bound (full version; not found)', True),
            ('A. Jones, A bound', False), ('A. Smith, A bounded game', False),
            ('A. Smith, Another text', False), ('', False)):
            with self.subTest(entry=entry):
                self.assertEqual(sources.matches(entry, fake_repo.source()),
                                 expected)

    def test_title_with_punctuation(self):
        record = fake_repo.source(
            authors=['Scott Barrett'],
            title='Environment and Statecraft: The Strategy of Treaty-Making')
        self.assertTrue(
            sources.matches(
                'S. Barrett, Environment and Statecraft: the strategy of '
                'treaty-making, OUP (2003)', record))

    def test_every_entry_needs_a_record(self):
        check = sources.unverified_problems
        self.assertEqual(check([], []), [])
        self.assertEqual(check([_ENTRY], [self._PREPRINT, self._PUBLISHED]), [])
        self.assertIn('no record', check([_ENTRY], [self._PREPRINT])[0])
        self.assertIn('no record', check([_ENTRY], [])[0])
        # By its title, the entry matches the preprint's record too.
        entry = _ENTRY.replace('doi:10.1145/3787968', 'the published version')
        self.assertEqual(check([entry], [self._PREPRINT]), [])

    def test_how_far_the_record_was_read_does_not_matter(self):
        for read in (*sources.READ, None):
            with self.subTest(read=read):
                self.assertEqual(
                    sources.unverified_problems([_ENTRY], [{
                        **self._PUBLISHED, 'read': read
                    }]), [])

    def test_matching_tolerates_malformed_records(self):
        for record in ({}, {
                'title': 3,
                'authors': 'x',
                'doi': 4,
                'arxiv': []
        }, {
                'title': 'A bound',
                'authors': [None]
        }):
            for entry in (_ENTRY, 'arXiv:1701.07614', 'A. Smith, A bound'):
                self.assertFalse(sources.matches(entry, record))


class GrowthTest(unittest.TestCase):
    """What may be added to a file that is otherwise fixed."""

    def setUp(self):
        super().setUp()
        self.before = [
            fake_repo.source(),
            fake_repo.source(title='Other', venue=None, links=[], read='none')
        ]
        self.after = copy.deepcopy(self.before)

    def test_nothing_changed(self):
        self.assertTrue(sources.only_adds(self.before, self.after))
        self.assertTrue(sources.appends_unread(self.before, self.after))

    def test_filling_in_what_was_empty(self):
        self.after[1]['venue'] = 'Journal'
        self.after[1]['links'] = ['https://a.b']
        self.after[0]['doi'] = '10.1145/1'
        self.after[0]['note'] = 'Why.'
        self.after[0]['uses'].append({
            'role': 'model',
            'place': 'p',
            'value': None
        })
        self.assertTrue(sources.only_adds(self.before, self.after))
        self.assertFalse(sources.appends_unread(self.before, self.after))

    def test_outcomes_are_empty_fields_until_they_are_filled(self):
        for role, key, value, other in (('lower_bound', 'improved_to', '> 2',
                                         '> 3'), ('poses_question', 'answered',
                                                  'part', 'full')):
            with self.subTest(key=key):
                use = {'role': role, 'place': 'p', 'value': '1'}
                without = [fake_repo.source(uses=[use])]
                filled = [fake_repo.source(uses=[{**use, key: value}])]
                changed = [fake_repo.source(uses=[{**use, key: other}])]
                self.assertTrue(sources.only_adds(without, filled))
                self.assertFalse(sources.only_adds(filled, changed))
                self.assertFalse(sources.only_adds(filled, without))
                self.assertFalse(sources.appends_unread(without, filled))

    def test_new_records_at_the_end(self):
        self.after.append(fake_repo.source(title='New'))
        self.assertTrue(sources.only_adds(self.before, self.after))
        self.assertFalse(sources.appends_unread(self.before, self.after))
        for read in ('abstract', 'quoted', 'none'):
            self.after[-1]['read'] = read
            self.assertTrue(sources.appends_unread(self.before, self.after))
        for read in (None, 'partly', ['full']):
            self.after[-1]['read'] = read
            self.assertFalse(sources.appends_unread(self.before, self.after))

    def test_changes_moves_and_removals_are_no_growth(self):

        def rename(records):
            records[0]['title'] = 'Another'

        def reread(records):
            records[1]['read'] = 'full'

        def shorten(records):
            records.pop()

        def swap(records):
            records.reverse()

        def insert(records):
            records.insert(0, fake_repo.source(title='New', read='none'))

        def drop_key(records):
            del records[0]['doi']

        def empty(records):
            records[0]['links'] = []

        def retype(records):
            records[0]['year'] = 2010.0

        def new_role(records):
            records[0]['uses'][0]['role'] = 'upper_bound'

        for change in (rename, reread, shorten, swap, insert, drop_key, empty,
                       retype, new_role):
            after = copy.deepcopy(self.before)
            change(after)
            with self.subTest(change=change.__name__):
                self.assertFalse(sources.only_adds(self.before, after))
                if change is not retype:
                    self.assertFalse(sources.appends_unread(self.before, after))


class TreeTest(unittest.TestCase):
    """The files of a tree."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)

    def test_result_without_a_file_has_no_problem(self):
        self.assertEqual(
            sources.result_problems(self.root, 'r', [_ENTRY], True), [])

    def test_result_problems(self):
        fake_repo.write_sources(self.root / 'results/r',
                                fake_repo.source(venue=None))
        path = self.root / sources.result_path('r')
        self.assertEqual(sources.result_problems(self.root, 'r', [], False), [])
        found = sources.result_problems(self.root, 'r', [_ENTRY], True)
        self.assertEqual(len(found), 2, found)
        self.assertIn('"venue" is empty', found[0])
        self.assertIn('no record', found[1])
        path.write_text('[]')
        self.assertEqual(len(sources.result_problems(self.root, 'r', [], True)),
                         1)

    def test_model_problems(self):
        record = fake_repo.source(venue=None)
        del record['uses']
        for name in ('drafted', 'sealed', 'bare'):
            pack = self.root / 'domains' / name
            pack.mkdir(parents=True)
            (pack / 'domain.json').write_text('{}')
            if name != 'bare':
                (pack / 'sources.json').write_text(sources.render([record]))
        self.assertEqual(sources.model_problems(self.root, ['drafted', 'bare']),
                         [
                             'domains/drafted/sources.json: source 1 '
                             '("A bound"): "venue" is empty'
                         ])

    def test_committed_records_are_well_formed(self):
        root = pathlib.Path(__file__).resolve().parents[2]
        for path in sorted(root.glob('results/*/sources.json')):
            self.assertEqual(
                sources.file_problems(path.read_text(), True, False), [], path)
            entries = json.loads(
                path.with_name('result.json').read_text())['unverified_sources']
            self.assertEqual(
                sources.unverified_problems(entries,
                                            sources.parse(path.read_text())),
                [], path)
        for path in sorted(root.glob('domains/*/sources.json')):
            self.assertEqual(
                sources.file_problems(path.read_text(), False, False), [], path)


if __name__ == '__main__':
    unittest.main()
