"""Tests for the pictures of the method: the loop and who does what."""

import math
import pathlib
import re
import unittest
import xml.etree.ElementTree

from loopgt.website import build
from loopgt.website import figure_wording
from loopgt.website import layout
from loopgt.website import loop_figure
from loopgt.website import roles_figure
from loopgt.website import sketch
from tests import website_fixture as fixture

_SVG = '{http://www.w3.org/2000/svg}'
_CSS = (pathlib.Path(__file__).resolve().parents[2] / 'loopgt' / 'website' /
        'static' / 'site.css').read_text()


def _svg(figure: str) -> xml.etree.ElementTree.Element:
    """Returns the picture of a figure, parsed."""
    start = figure.index('<svg')
    picture = figure[start:figure.index('</svg>', start) + len('</svg>')]
    return xml.etree.ElementTree.fromstring(
        picture.replace('<svg ', f'<svg xmlns="{_SVG[1:-1]}" ', 1))


def _words(picture: xml.etree.ElementTree.Element) -> list[str]:
    return [text.text for text in picture.iter(f'{_SVG}text')]


class SketchTest(unittest.TestCase):
    """The pen that draws as by hand."""

    def test_one_seed_draws_the_same_every_time(self):
        first, second = sketch.Pen(3), sketch.Pen(3)
        self.assertEqual(first.ellipse((0, 0), 10, 10),
                         second.ellipse((0, 0), 10, 10))
        self.assertNotEqual(
            sketch.Pen(3).ellipse((0, 0), 10, 10),
            sketch.Pen(4).ellipse((0, 0), 10, 10))

    def test_a_smooth_path_is_relative_and_loses_nothing(self):
        points = [(0.04, 10.06), (12.35, -3.3), (40, 7.75), (55.55, 20)]
        path = sketch.smooth(points)
        self.assertTrue(path.startswith('M0 10.1c'), path)
        self.assertNotIn('C', path)
        # Back to where each point is: rounded once, as before, with no error
        # that adds up along the path.
        numbers = [float(n) for n in re.findall(r'-?\d*\.?\d+', path)]
        here = (numbers[0], numbers[1])
        ends = []
        for at in range(2, len(numbers), 6):
            here = (here[0] + numbers[at + 4], here[1] + numbers[at + 5])
            ends.append(here)
        for (x, y), (want_x, want_y) in zip(ends, points[1:]):
            self.assertAlmostEqual(x, round(want_x, 1), places=6)
            self.assertAlmostEqual(y, round(want_y, 1), places=6)

    def test_a_rectangle_keeps_to_its_outline(self):
        # pylint: disable-next=protected-access
        outline = sketch._rounded_rectangle(10, 20, 100, 40, 8)
        for i in range(200):
            x, y = outline(i / 200)
            on_side = (math.isclose(x, 10) or math.isclose(x, 110) or
                       math.isclose(y, 20) or math.isclose(y, 60))
            corners = ((18, 28), (102, 28), (102, 52), (18, 52))
            on_corner = any(
                math.isclose(math.dist((x, y), corner), 8, abs_tol=1e-9)
                for corner in corners)
            with self.subTest(fraction=i / 200):
                self.assertTrue(on_side or on_corner, (x, y))
                self.assertTrue(10 - 1e-9 <= x <= 110 + 1e-9)
                self.assertTrue(20 - 1e-9 <= y <= 60 + 1e-9)


class LoopTest(unittest.TestCase):
    """The loop, on the overview and on the page about the method."""

    def test_it_names_the_stations_and_holds_no_numbers(self):
        figure = loop_figure.picture()
        picture = _svg(figure)
        words = _words(picture)
        for name, does in figure_wording.LOOP_STATIONS:
            self.assertIn(name, words)
            self.assertIn(does, words)
        # The numbers of the records stand below the picture, not on it.
        self.assertNotIn('badge', figure)
        self.assertFalse(any(word.isdigit() for word in words), words)
        self.assertIn(figure_wording.LOOP_AGENTS, words)
        self.assertIn(figure_wording.LOOP_PEOPLE, words)
        # The survey's review, and the way back from the seal to the survey.
        self.assertIn(figure_wording.LOOP_SURVEY, words)
        self.assertIn(figure_wording.LOOP_NEXT, words)
        self.assertEqual(
            picture.find(f'{_SVG}title').text, figure_wording.LOOP_TITLE)
        self.assertEqual(picture.get('aria-labelledby'),
                         'loop-title loop-description')

    def test_it_is_the_same_at_every_build(self):
        self.assertEqual(loop_figure.picture(), loop_figure.picture())

    def test_it_moves_without_a_script_or_a_style_of_its_own(self):
        figure = loop_figure.picture()
        picture = _svg(figure)
        self.assertNotIn(' style=', figure)
        self.assertNotIn('<script', figure)
        self.assertNotIn('<style', figure)
        moving = [
            g for g in picture.iter(f'{_SVG}g') if g.get('class') == 'moving'
        ]
        self.assertEqual(len(moving), 1)
        # Three dots on the straight way and one that goes back once.
        self.assertEqual(len(list(moving[0].iter(f'{_SVG}animateMotion'))), 4)
        # A reader who asks for less motion sees it still.
        reduced = _CSS[_CSS.index('@media (prefers-reduced-motion: reduce)'):]
        self.assertRegex(reduced, r'\.loop \.moving \{\s*display: none;')

    def test_its_legend_names_each_colour(self):
        figure = loop_figure.picture()
        for kind, words in figure_wording.LOOP_LEGEND:
            self.assertIn(f'class="key key-{kind}"', figure)
            self.assertIn(words, figure)


class RolesTest(unittest.TestCase):
    """Who does what, on the page about the method."""

    def test_every_box_has_its_words(self):
        picture = _svg(roles_figure.picture())
        words = _words(picture)
        for title, lines in figure_wording.ROLES_BOXES.values():
            self.assertIn(title, words)
            for line in lines:
                self.assertIn(line, words)
        for stage in figure_wording.ROLES_STAGES:
            self.assertIn(stage, words)
        for name, does in figure_wording.ROLES_LANES:
            self.assertIn(name, words)
            self.assertIn(does, words)

    def test_it_is_the_same_at_every_build_and_has_no_style(self):
        figure = roles_figure.picture()
        self.assertEqual(figure, roles_figure.picture())
        self.assertNotIn(' style=', figure)
        self.assertIn(figure_wording.ROLES_NOTE, figure)


class PagesTest(fixture.SiteTestCase):
    """Where the pictures stand, and the font of their words."""

    def test_the_overview_shows_the_loop_and_leads_to_the_method(self):
        page = build.files(self.corpus())['index.html']
        loop = page.index('class="sketch loop"')
        self.assertLess(page.index('class="head hero"'), loop)
        self.assertLess(loop, page.index('class="numbers"'))
        more = figure_wording.LOOP_MORE
        self.assertIn(f'<p class="more"><a href="method.html">{more}</a>', page)
        # Its numbers below say what a line below the loop would.
        self.assertNotIn('loop-counts', page)

    def test_the_method_shows_both_pictures_before_its_text(self):
        page = build.files(self.corpus())['method.html']
        head = page[page.index('class="head"'):page.index('</section>')]
        self.assertIn('class="lead"', head)
        loop = page.index('class="sketch loop"')
        roles = page.index('class="sketch roles"')
        text = page.index('class="measure"')
        self.assertLess(loop, roles)
        self.assertLess(roles, text)
        self.assertIn(f'<h2>{figure_wording.ROLES}</h2>', page)
        # Below the loop, the numbers of the records, each a link to its list.
        line = page[page.index('<figcaption class="loop-counts">'):]
        line = line[:line.index('</figcaption>')]
        self.assertLess(loop, page.index('class="loop-counts"'))
        self.assertLess(page.index('class="loop-counts"'), roles)
        for target, (one, many) in zip(
            (layout.MODELS, layout.QUESTIONS, layout.RESULTS),
                figure_wording.LOOP_COUNTS):
            self.assertRegex(line,
                             rf'<a href="{target}">\d+ ({one}|{many})</a>')
        self.assertEqual(line.count(' · '), 2)

    def test_the_font_comes_with_its_license_and_from_the_site(self):
        files = build.files(self.corpus())
        self.assertIsInstance(files[layout.FONT], bytes)
        self.assertTrue(files[layout.FONT].startswith(b'wOF2'))
        self.assertIn('SIL Open Font License', files[layout.FONT_LICENSE])
        self.assertIn(f'url("{layout.FONT}")', files[layout.STYLE])
        policy = re.search(
            r'http-equiv="Content-Security-Policy" '
            r'content="([^"]*)"', files['index.html'])
        self.assertIn("font-src 'self'", policy.group(1).replace('&#x27;', "'"))


if __name__ == '__main__':
    unittest.main()
