"""Tests for loopgt.records.citations."""

import unittest

from loopgt.records import citations

# The same paper, as a Researcher and a Reviewer listed it.
_BY_RESEARCHER = (
    'V. Singh and P. N. Brown, Worst-case Equilibria in Networked Resource '
    'Allocation Games rest on a Knife-Edge, CDC 2025, pp. 4409–4414, '
    'doi:10.1109/CDC57313.2025.11312498 (full text unavailable to the '
    'Reviewer)')
_BY_REVIEWER = (
    'V. Singh and P. N. Brown, “Worst-case Equilibria in Networked Resource '
    'Allocation Games rest on a Knife-Edge,” 2025 IEEE 64th Conference on '
    'Decision and Control (CDC), pp. 4409–4414, '
    'doi:10.1109/CDC57313.2025.11312498.')


class DoiTest(unittest.TestCase):
    """Finding the DOI of an entry."""

    def test_forms(self):
        for text in ('doi:10.1145/3787968', 'DOI 10.1145/3787968.',
                     'https://doi.org/10.1145/3787968, read in part',
                     '(doi:10.1145/3787968)',
                     '<https://doi.org/10.1145/3787968>',
                     '[A bound](https://doi.org/10.1145/3787968).',
                     '[10.1145/3787968](https://doi.org/10.1145/3787968)',
                     '`10.1145/3787968`', '“10.1145/3787968”',
                     "'10.1145/3787968'", '*doi:10.1145/3787968*;',
                     '_10.1145/3787968_', '{10.1145/3787968}',
                     '(see [this](https://doi.org/10.1145/3787968)).'):
            with self.subTest(text=text):
                self.assertEqual(citations.doi(text), '10.1145/3787968')

    def test_brackets_and_underscores_of_the_doi_stay(self):
        for found in (
                '10.1016/s0304-3975(02)00829-0',
                '10.1002/(sici)1097-0118(199601)21:1<1::aid-jgt1>3.0.co;2-f',
                '10.1007/978-3-540-77105-0_5', '10.1000.10/123',
                '10.1000/x(1)'):
            with self.subTest(found=found):
                self.assertEqual(citations.doi(f'See ({found}).'), found)

    def test_case_does_not_matter(self):
        self.assertEqual(citations.doi('10.1109/CDC57313.2025.11312498'),
                         '10.1109/cdc57313.2025.11312498')

    def test_first_of_several(self):
        self.assertEqual(citations.doi('doi:10.1145/2, extends doi:10.1145/1.'),
                         '10.1145/2')

    def test_none(self):
        for text in ('Smith (2010).', 'arXiv:2010.1145/1', 'p. 10.5/2',
                     'doi:10.1145/.', 'doi:10.1145', ''):
            with self.subTest(text=text):
                self.assertIsNone(citations.doi(text))


class SameSourceTest(unittest.TestCase):
    """Entries that name one source, and entries that name two."""

    def _assert_same(self, first, second, expected=True):
        for one, other in ((first, second), (second, first)):
            with self.subTest(one=one, other=other):
                self.assertIs(citations.same_source(one, other), expected)

    def test_same_doi(self):
        self._assert_same(_BY_RESEARCHER, _BY_REVIEWER)

    def test_same_citation(self):
        self._assert_same(
            'A. Smith, "On bounds", Games 3(2), pp. 4–9, 2010.',
            'a. smith, “On Bounds,” *Games* 3 (2), pp 4-9 (2010)')
        self._assert_same('J. de Jong, ``Uniform games\'\', WAOA 2017',
                          'J. de Jong, \'Uniform games\', WAOA  2017.')

    def test_another_doi(self):
        self._assert_same('Smith (2010), doi:10.1145/1',
                          'Smith (2010), doi:10.1145/11', False)

    def test_doi_of_another_work_in_the_remarks(self):
        self._assert_same('Smith, journal version, doi:10.1145/2',
                          'Jones, doi:10.1145/1; extended in 10.1145/2', False)

    def test_another_citation(self):
        for other in ('Smith (2011)', 'Smith', 'Smith (2010), full version'):
            self._assert_same('Smith (2010)', other, False)
        # A DOI in one of them only, and no other difference known.
        self._assert_same('Smith (2010)', 'Smith (2010), doi:10.1145/1', False)

    def test_symbols_and_digits_are_not_punctuation(self):
        self._assert_same('Games with n + 1 players', 'Games with n 1 players',
                          False)
        self._assert_same('Theorem 1.2', 'Theorem 12', False)

    def test_entries_of_punctuation_only(self):
        self._assert_same('?', '--', False)
        self._assert_same('?', '?')


class DistinctTest(unittest.TestCase):
    """Listing each source of a review once."""

    def test_first_wording_stays(self):
        self.assertEqual(citations.distinct([_BY_RESEARCHER, _BY_REVIEWER]),
                         [_BY_RESEARCHER])

    def test_the_order_stays(self):
        self.assertEqual(
            citations.distinct(
                ['Smith (2010).', 'Jones (2009)', '"Smith", 2010', 'Müller']),
            ['Smith (2010).', 'Jones (2009)', 'Müller'])

    def test_nothing(self):
        self.assertEqual(citations.distinct([]), [])


if __name__ == '__main__':
    unittest.main()
