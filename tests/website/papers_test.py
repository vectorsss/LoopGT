"""Tests for loopgt.website.papers: the paper table."""

import itertools
import unittest

from loopgt.website import papers
from tests import fake_repo


def _entry(unit='r1', position=0, seen=0, **fields):
    record = fake_repo.source(**fields)
    return papers.Entry(record, unit, True, position, seen)


def _table(*entries):
    """Returns the table, and checks that the order of the records is free."""
    tables = [papers.table(order) for order in itertools.permutations(entries)]
    shown = [[(paper.slug, paper.title, paper.texts, paper.read)
              for paper in table.papers]
             for table in tables]
    for other in shown[1:]:
        assert other == shown[0], (other, shown[0])
    return tables[0]


class MergeTest(unittest.TestCase):
    """Which records are of one paper."""

    def test_the_same_doi(self):
        table = _table(
            _entry('r1', title='A bound', doi='10.1000/ABC'),
            _entry('r2', title='A Bound, revised', doi='10.1000/abc'))
        self.assertEqual(len(table.papers), 1)
        self.assertEqual(table.lookalikes, ())

    def test_the_same_arxiv_id_in_other_versions(self):
        table = _table(
            _entry('r1', title='A bound', arxiv='1701.07614v1'),
            _entry('r2', title='Another title', arxiv='1701.07614v3'),
            _entry('r3', title='A third', arxiv='1701.07615'))
        self.assertEqual(len(table.papers), 2)

    def test_the_same_arxiv_id_joins_two_dois(self):
        table = _table(
            _entry('r1', doi='10.1000/conference', arxiv='1701.07614'),
            _entry('r2', doi='10.1000/journal', arxiv='1701.07614v2'))
        self.assertEqual(len(table.papers), 1)

    def test_a_preprint_without_an_id_and_its_published_version(self):
        table = _table(
            _entry('r1',
                   authors=['B. Hao', 'C. Michini'],
                   title='Price of anarchy in paving matroid games',
                   venue='Optimization Online preprint',
                   year=2023,
                   links=['https://example.org/pre.pdf'],
                   read='full'),
            _entry('r1',
                   position=1,
                   authors=['Bainian Hao', 'Carla Michini'],
                   title='Price of Anarchy in Paving Matroid Games',
                   venue='ACM Trans. Econ. Comput. 14(3)',
                   year=2026,
                   doi='10.1145/3787968',
                   links=['https://doi.org/10.1145/3787968'],
                   read='none'))
        self.assertEqual(len(table.papers), 1)
        paper = table.papers[0]
        self.assertEqual([text.venue for text in paper.texts], [
            'ACM Trans. Econ. Comput. 14(3), 2026',
            'Optimization Online preprint, 2023'
        ])
        self.assertEqual([text.read for text in paper.texts], ['none', 'full'])
        self.assertEqual(
            [link for text in paper.texts for link in text.links],
            ['https://doi.org/10.1145/3787968', 'https://example.org/pre.pdf'])
        self.assertEqual(paper.year, 2026)
        self.assertEqual(paper.read, 'full')
        self.assertEqual(paper.label, 'Hao and Michini (2026)')

    def test_an_arxiv_preprint_and_its_published_version(self):
        table = _table(
            _entry('r1', arxiv='1701.07614', venue='arXiv preprint', year=2017),
            _entry('r2', doi='10.1000/journal', venue='Journal', year=2019))
        self.assertEqual(len(table.papers), 1)
        self.assertEqual(table.papers[0].venue, 'Journal, 2019')

    def test_an_arxiv_doi_is_a_preprint(self):
        table = _table(
            _entry('r1', doi='10.48550/arXiv.1701.07614', year=2020),
            _entry('r2', arxiv='1701.07614', year=2017, venue='Proceedings'))
        self.assertEqual(table.papers[0].venue, 'Proceedings, 2017')

    def test_two_dois_with_one_title_and_authors_are_two_versions(self):
        table = _table(
            _entry('r1',
                   doi='10.1000/conference',
                   venue='Proceedings',
                   year=2024),
            _entry('r2', doi='10.1000/journal', venue='Journal', year=2026))
        self.assertEqual(len(table.papers), 1)
        self.assertEqual(len(table.papers[0].texts), 2)
        self.assertEqual(table.papers[0].venue, 'Journal, 2026')
        self.assertEqual(table.lookalikes, ())

    def test_two_arxiv_ids_are_not_joined_by_the_title(self):
        table = _table(_entry('r1', arxiv='1701.07614'),
                       _entry('r2', arxiv='1801.07614'))
        self.assertEqual(len(table.papers), 2)
        self.assertEqual(len(table.lookalikes), 1)
        self.assertIn('other identifiers', table.lookalikes[0][2])

    def test_a_record_without_an_id_does_not_choose(self):
        table = _table(_entry('r1', arxiv='1701.07614'),
                       _entry('r2', arxiv='1801.07614'), _entry('r3'))
        self.assertEqual(len(table.papers), 3)
        self.assertEqual(len(table.lookalikes), 3)

    def test_records_without_an_id_join_each_other(self):
        table = _table(_entry('r1'), _entry('r2'), _entry('r3'))
        self.assertEqual(len(table.papers), 1)
        self.assertEqual(len(table.papers[0].entries), 3)

    def test_other_authors_are_another_paper(self):
        table = _table(_entry('r1', authors=['A. Smith']),
                       _entry('r2', authors=['A. Jones']))
        self.assertEqual(len(table.papers), 2)
        self.assertIn('different authors', table.lookalikes[0][2])

    def test_similar_titles_are_reported(self):
        authors = ['B. Hao', 'C. Michini']
        table = _table(
            _entry('r1',
                   authors=authors,
                   title='Inefficiency: the impact of symmetry and graph '
                   'structure'),
            _entry('r2',
                   authors=authors,
                   title='Inefficiency: the impact of symmetry and network '
                   'structure',
                   doi='10.1000/x'),
            _entry('r3', authors=authors, title='Series-parallel networks'))
        self.assertEqual(len(table.papers), 3)
        self.assertEqual(len(table.lookalikes), 1)
        self.assertIn('similar titles', table.lookalikes[0][2])

    def test_accents_and_punctuation_do_not_matter(self):
        table = _table(
            _entry('r1', authors=['V. Bilò'], title='A “unifying” tool'),
            _entry('r2', authors=['Vittorio Bilo'], title='A unifying tool!'))
        self.assertEqual(len(table.papers), 1)

    def test_the_paper_of_a_record(self):
        first, second = _entry('r1'), _entry('r2', title='Another')
        table = papers.table([first, second])
        self.assertIs(table.paper_of(second).entries[0], second)

    def test_the_same_text_is_listed_once(self):
        table = _table(_entry('r1', read='abstract'), _entry('r2', read='full'))
        self.assertEqual(len(table.papers[0].texts), 1)
        self.assertEqual(table.papers[0].texts[0].read, 'full')

    def test_the_reading_of_a_paper(self):
        for reads, expected in ((('none', 'quoted'),
                                 'quoted'), (('abstract', 'full'), 'full'),
                                ((None, 'none'), 'none'), ((None, None), None)):
            with self.subTest(reads=reads):
                table = papers.table(
                    _entry(f'r{number}', read=read)
                    for number, read in enumerate(reads))
                self.assertEqual(table.papers[0].read, expected)


class FullNameTest(unittest.TestCase):
    """The full names of the authors of a paper."""

    def test_from_any_record_of_the_paper(self):
        authors = ['A. Smith', 'B. Jones']
        table = _table(
            _entry('r1', authors=authors, doi='10.1000/x'),
            _entry('r2',
                   authors=['Adam Smith', 'B. Jones'],
                   full_names=['Adam Smith', 'Bob Jones'],
                   doi='10.1000/x',
                   venue='arXiv preprint'))
        paper = table.papers[0]
        self.assertEqual(paper.authors, ('A. Smith', 'B. Jones'))
        self.assertEqual(paper.names, ('Adam Smith', 'Bob Jones'))
        self.assertEqual(paper.label, 'Smith and Jones (2010)')

    def test_none(self):
        paper = _table(_entry(authors=['A. Smith', 'B. Jones'])).papers[0]
        self.assertEqual(paper.full_names, (None, None))
        self.assertEqual(paper.names, ('A. Smith', 'B. Jones'))

    def test_only_the_same_surname_and_initial(self):
        names = papers.full_names([{
            'authors': ['A. Smith', 'B. Jones', 'C. Wu'],
            'full_names': ['Adam Smith', 'Bob Jones', None]
        }], ['A. Smith', 'C. Jones', 'C. Wu'])
        self.assertEqual(names, ('Adam Smith', None, None))


class SlugTest(unittest.TestCase):
    """The name of a paper in addresses."""

    def test_form(self):
        for authors, title, slug in (
            (['G. Christodoulou',
              'E. Koutsoupias'], 'The price of anarchy of finite games',
             'christodoulou-koutsoupias-the-price-of-anarchy-of-finite-games'),
            (['V. Bilò'], 'A “tool”: part 1', 'bilo-a-tool-part-1'),
            (['J. de Jong', 'W. Kern', 'B. Steenhuisen',
              'M. Uetz'], 'k-uniform games', 'de-jong-et-al-k-uniform-games'),
            (['A. Smith'], 'ΩΨ', 'smith'), ([], '', 'paper')):
            with self.subTest(slug=slug):
                self.assertEqual(
                    papers.base_slug(
                        fake_repo.source(authors=authors, title=title)), slug)
        long = papers.base_slug(fake_repo.source(title='word ' * 60))
        self.assertLessEqual(len(long), 120)
        self.assertTrue(long.endswith('-word'))

    def test_a_later_record_changes_no_slug(self):
        first = _entry('r1', seen=1, title='A bound', doi='10.1000/x')
        other = _entry('r1', 1, seen=1, title='Other')
        before = {p.title: p.slug for p in papers.table([first, other]).papers}
        for later in (
                # Another title, the same DOI, and first in the alphabet.
                _entry('a0', seen=2, title='A 1st bound', doi='10.1000/x'),
                # The published version of a preprint.
                _entry('a0', seen=2, title='Other', doi='10.1000/y', year=2030),
                # Another paper with the same title and authors.
                _entry('a0', seen=2, title='A bound', doi='10.1000/a'),
                _entry('a0', seen=2, title='Something new')):
            with self.subTest(later=later.record['title']):
                table = papers.table([later, other, first])
                found = {
                    entry.record['title'] + entry.unit: paper.slug
                    for paper in table.papers for entry in paper.entries
                }
                self.assertEqual(found['A boundr1'], before['A bound'])
                self.assertEqual(found['Otherr1'], before['Other'])
                slugs = [paper.slug for paper in table.papers]
                self.assertEqual(len(set(slugs)), len(slugs))

    def test_the_older_paper_keeps_the_slug_when_it_gains_a_record(self):
        # Two arXiv ids keep one title and authors two papers.
        table = _table(_entry('r1', seen=1, arxiv='1701.00002'),
                       _entry('r2', seen=2, arxiv='1701.00001'),
                       _entry('r3', seen=3, arxiv='1701.00002'))
        self.assertEqual({p.slug: p.texts[0].arxiv for p in table.papers}, {
            'smith-a-bound': '1701.00002',
            'smith-a-bound-2': '1701.00001'
        })

    def test_a_second_paper_gets_a_number(self):
        table = _table(_entry('r1', seen=1, arxiv='1701.00002'),
                       _entry('r2', seen=2, arxiv='1701.00001'))
        self.assertEqual({p.slug: p.texts[0].arxiv for p in table.papers}, {
            'smith-a-bound': '1701.00002',
            'smith-a-bound-2': '1701.00001'
        })


class NameTest(unittest.TestCase):
    """Names of authors."""

    def test_surname(self):
        for author, name in (('G. Christodoulou',
                              'Christodoulou'), ('J. H. Seaton', 'Seaton'),
                             ('J. de Jong', 'de Jong'), ('N. Stier-Moses',
                                                         'Stier-Moses'),
                             ('J.-P. Serre', 'Serre'), ('Scott Barrett',
                                                        'Barrett'),
                             ('Ludwig van Beethoven',
                              'van Beethoven'), ('Plato', 'Plato')):
            self.assertEqual(papers.surname(author), name)

    def test_label(self):
        for authors, year, label in ((['A. Smith'], 2010, 'Smith (2010)'), ([
                'A. Smith', 'B. Jones'
        ], 2010, 'Smith and Jones (2010)'), (['A. Smith', 'B. Jones',
                                              'C. Wu'], 2010,
                                             'Smith, Jones and Wu (2010)'), ([
                                                 'A. Smith', 'B. Jones',
                                                 'C. Wu', 'D. Li'
                                             ], 2010, 'Smith et al. (2010)'),
                                     (['A. Smith'], None,
                                      'Smith'), ([], 2010, 'A bound (2010)')):
            table = papers.table([_entry(authors=authors, year=year)])
            self.assertEqual(table.papers[0].label, label)

    def test_papers_of_the_same_authors_and_year_get_letters(self):
        first = _entry('r1',
                       seen=1,
                       title='Inefficiency',
                       authors=['B. Hao', 'C. Michini'],
                       year=2024,
                       doi='10.1000/a')
        second = _entry('r2',
                        seen=2,
                        title='Series-parallel',
                        authors=['B. Hao', 'C. Michini'],
                        year=2024,
                        doi='10.1000/b')
        alone = _entry('r3',
                       seen=1,
                       title='Other',
                       authors=['B. Hao'],
                       year=2024)
        found = {p.title: p.label for p in _table(first, second, alone).papers}
        # By when they entered the repository, as slugs are numbered.
        self.assertEqual(
            found, {
                'Inefficiency': 'Hao and Michini (2024a)',
                'Series-parallel': 'Hao and Michini (2024b)',
                'Other': 'Hao (2024)',
            })

    def test_venue(self):
        for venue, year, shown in (('STOC 2005, 67-73', 2005,
                                    'STOC 2005, 67-73'),
                                   ('Algorithmica 61', 2011,
                                    'Algorithmica 61, 2011'),
                                   (None, 2011, '2011'), (None, None, None),
                                   ('Journal', None, 'Journal')):
            self.assertEqual(
                papers.venue(fake_repo.source(venue=venue, year=year)), shown)


if __name__ == '__main__':
    unittest.main()
