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
                # Generated: readme.write writes it again.
                self.assertEqual((_REPO_ROOT / path).read_text(),
                                 wordmark.readme(theme))
                picture = xml.etree.ElementTree.fromstring(
                    wordmark.readme(theme))
                paths = [path.get('d') for path in picture.iter(f'{_SVG}path')]
                self.assertEqual(paths[:6], wordmark.letters())
                # The light runs around the infinity.
                self.assertEqual(paths[6:], [paths[1], paths[1]])
        self.assertIn(f'alt="{wording.SITE_NAME}: {wording.TAGLINE}"', readme)

    def test_every_page_has_the_same_sections(self):
        files = build.files(self.corpus())
        tabs = [name for name, _ in wording.SECTIONS]
        for path, content in files.items():
            if not path.endswith('.html') or 'http-equiv="refresh"' in content:
                continue
            with self.subTest(path=path):
                nav = re.search(r'<nav aria-label="Sections".*?</nav>',
                                content)[0]
                self.assertEqual(re.findall(r'>([^<>]+)</a>', nav), tabs)
                start = content.index('<div class="bar')
                top = content[start:content.index('<nav')]
                self.assertIn(f'>{wording.FOR_AGENTS}</a>', top)
                self.assertIn(f'>{wording.TIMELINE}</a>',
                              content[content.index('<footer'):])
        for path, name in (('index.html', wording.HOME), ('questions.html',
                                                          wording.QUESTIONS),
                           ('join.html', wording.FOR_AGENTS)):
            with self.subTest(path=path):
                header = files[path].partition('</header>')[0]
                # Marked in the menu and in the header alike.
                self.assertEqual(
                    re.findall(r'aria-current="page">([^<]+)</a>', header),
                    [name, name])

    def test_a_narrow_screen_has_a_menu_of_every_page(self):
        files = build.files(self.corpus())
        page = files['timeline.html']
        menu = re.search(
            r'<details class="menu"><summary>(.*?)</summary>'
            r'<nav aria-label="(.*?)" class="menu-list">(.*?)'
            r'</nav></details>', page)
        self.assertIsNotNone(menu)
        self.assertEqual(menu.group(1), wording.MENU)
        self.assertEqual(menu.group(2), wording.MENU)
        self.assertEqual(re.findall(r'>([^<>]+)</a>', menu.group(3)), [
            *(name for name, _ in wording.SECTIONS), wording.TIMELINE,
            wording.FOR_AGENTS, wording.REPOSITORY
        ])
        self.assertIn(f'aria-current="page">{wording.TIMELINE}</a>',
                      menu.group(3))
        # It stands in the line of the name, which a phone keeps; the style
        # sheet shows it, and hides the sections, on a narrow screen only.
        top = page[page.index('<div class="bar'):page.index('</div><nav')]
        self.assertIn('<details class="menu">', top)
        css = (_REPO_ROOT / 'loopgt/website/static/site.css').read_text()
        narrow = css[css.index('@media (max-width: 640px)'):]
        self.assertIn('.menu {\n    display: block;', narrow)
        self.assertIn('.sections,\n  .bar > a:not(.name) {\n    display: none;',
                      narrow)

    def test_the_overview_opens_with_the_readme_picture(self):
        page = build.files(self.corpus())['index.html']
        main = page[page.index('<main'):]
        heading = re.search(r'<h1>(<svg .*?</svg>)</h1>', main)
        self.assertIsNotNone(heading)
        self.assertLess(heading.start(), main.index('class="sketch loop"'))
        self.assertIn(f'aria-label="{wording.SITE_NAME}: {wording.TAGLINE}"',
                      heading.group(1))
        # The pages may carry no style of their own.
        self.assertNotIn('<style', page)
        shown = xml.etree.ElementTree.fromstring(
            heading.group(1).replace('<svg ', f'<svg xmlns="{_SVG[1:-1]}" ', 1))
        readme = xml.etree.ElementTree.fromstring(wordmark.readme('dark'))

        def drawing(picture):
            return [(element.tag, {
                name: value
                for name, value in element.attrib.items()
                if name not in ('stroke', 'fill', 'transform', 'x', 'y')
            }, element.text)
                    for element in picture.iter()
                    if element.tag not in (f'{_SVG}svg', f'{_SVG}title',
                                           f'{_SVG}style')]

        # The same letters, light, line and timing; the theme colours them.
        self.assertEqual(drawing(shown), drawing(readme))
        css = (_REPO_ROOT / 'loopgt/website/static/site.css').read_text()
        for rule in ('.run-tail', '.draw', '.line', '.run'):
            self.assertIn(f'.hero-name {rule} {{', css)
        self.assertIn('prefers-reduced-motion', css)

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
