"""Tests for the header of the site's pages: the name of the site."""

import unittest

from loopgt.website import build
from tests import website_fixture as fixture


class HeaderTest(fixture.SiteTestCase):
    """The header of every page."""

    def test_the_header_draws_the_name_with_an_infinity(self):
        files = build.files(self.corpus())
        page = files['index.html']
        header = page[page.index('<header>'):page.index('</header>')]
        # L∞pGT: the two letters o are one drawn infinity, and the link still
        # names the site in words.
        self.assertIn('aria-label="LoopGT"', header)
        self.assertIn('class="name"', header)
        self.assertRegex(header, r'>L<svg [^>]*class="infinity"')
        self.assertIn('</svg>pGT</a>', header)
        self.assertIn('<title>', page)
        self.assertIn(' · LoopGT</title>', page)
        self.assertIn('rel="icon" type="image/svg+xml" href="favicon.svg"',
                      page)
        self.assertIn('favicon.svg', files)


if __name__ == '__main__':
    unittest.main()
