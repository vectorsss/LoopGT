"""Tests for the page of a missing address and the list of the pages."""

import re
import unittest

from loopgt.website import build
from loopgt.website import layout
from loopgt.website import wording
from tests import website_fixture as fixture


class NotFoundTest(fixture.SiteTestCase):
    """GitHub Pages serves 404.html for any missing address, at any depth."""

    def test_every_address_is_full(self):
        page = build.files(self.corpus())[layout.NOT_FOUND]
        self.assertIn('<meta name="robots" content="noindex">', page)
        self.assertIn(wording.NOT_FOUND_LEAD, page)
        for address in re.findall(r'(?:href|src)="([^"]+)"', page):
            with self.subTest(address=address):
                self.assertTrue(address.startswith(('https://', '#')), address)

    def test_the_sitemap_lists_the_pages_but_short_links(self):
        files = build.files(self.corpus())
        found = re.findall(r'<loc>([^<]+)</loc>', files[layout.SITEMAP])
        site = wording.pages_url()
        self.assertIn(site, found)
        self.assertIn(f'{site}questions/toy_tree_games.html', found)
        self.assertEqual(
            len(found),
            sum(path.endswith('.html') for path in files) - sum(
                path.startswith(layout.SHORT_DIR) and path.endswith('.html')
                for path in files) - 1)
        self.assertFalse(any(layout.NOT_FOUND in url for url in found))
        self.assertFalse(any(f'/{layout.SHORT_DIR}' in url for url in found))


if __name__ == '__main__':
    unittest.main()
