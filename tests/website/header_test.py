"""Tests for the header of the site's pages: the name of the site."""

import pathlib
import re
import unittest
import xml.etree.ElementTree

from loopgt.website import build
from loopgt.website import wording
from loopgt.website import wordmark
from tests import website_fixture as fixture

_SVG = '{http://www.w3.org/2000/svg}'
_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]


class HeaderTest(fixture.SiteTestCase):
    """The header of every page."""

    def test_the_header_draws_the_name_as_one_picture(self):
        files = build.files(self.corpus())
        page = files['index.html']
        header = page[page.index('<header>'):page.index('</header>')]
        # L∞pGT is one picture, and the link still names the site in words.
        link = re.search(r'<a [^>]*class="name"[^>]*>(.*?)</a>', header)
        self.assertIsNotNone(link)
        self.assertIn('aria-label="LoopGT"', link.group(0))
        self.assertRegex(link.group(1), r'^<svg [^>]*class="wordmark"')
        self.assertTrue(link.group(1).endswith('</svg>'))
        self.assertIn('aria-hidden="true"', link.group(1))
        self.assertIn('stroke="currentColor"', link.group(1))
        self.assertIn('<title>', page)
        self.assertIn(' · LoopGT</title>', page)
        self.assertIn('rel="icon" type="image/svg+xml" href="favicon.svg"',
                      page)
        self.assertIn('favicon.svg', files)

    def test_the_letters_are_strokes_of_one_width(self):
        picture = xml.etree.ElementTree.fromstring(
            str(wordmark.svg()).replace('<svg ', f'<svg xmlns="{_SVG[1:-1]}" ',
                                        1))
        self.assertEqual(picture.get('stroke-width'), str(wordmark.STROKE))
        paths = picture.findall(f'{_SVG}path')
        # L, the infinity, the stem and the bowl of the p, G and T.
        self.assertEqual(len(paths), 6)
        for path in paths:
            self.assertIsNone(path.get('stroke-width'))
        self.assertEqual(paths[1].get('d'),
                         wordmark.infinity(*_start(paths[1].get('d'))))

    def test_the_readme_shows_the_name_drawn_the_same_way(self):
        readme = (_REPO_ROOT / 'README.md').read_text()
        for theme in ('light', 'dark'):
            with self.subTest(theme=theme):
                path = f'docs/images/loopgt-{theme}.svg'
                self.assertIn(f'"{path}"', readme)
                # Generated: wordmark.readme(theme) writes it again.
                self.assertEqual((_REPO_ROOT / path).read_text(),
                                 wordmark.readme(theme))
                picture = xml.etree.ElementTree.fromstring(
                    wordmark.readme(theme))
                paths = [path.get('d') for path in picture.iter(f'{_SVG}path')]
                self.assertEqual(paths[:6], wordmark.letters())
                # The light runs around the infinity.
                self.assertEqual(paths[6:], [paths[1], paths[1]])
        self.assertIn(f'alt="{wording.SITE_NAME}: {wording.TAGLINE}"', readme)

    def test_the_icon_is_the_infinity_of_the_name(self):
        files = build.files(self.corpus())
        icon = xml.etree.ElementTree.fromstring(files['favicon.svg'])
        path = icon.find(f'{_SVG}path')
        self.assertEqual(path.get('d'), wordmark.infinity(18, 18))


def _start(path: str) -> tuple[float, float]:
    """Returns the point a path starts at: the centre of an infinity."""
    x, y = re.match(r'M([\d.]+) ([\d.]+)', path).groups()
    return float(x), float(y)


if __name__ == '__main__':
    unittest.main()
