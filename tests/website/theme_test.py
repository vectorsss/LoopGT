"""Tests for the light and dark themes of the site: colours and contrast."""

import json
import pathlib
import re
import shutil
import subprocess
import unittest

from loopgt.website import build
from loopgt.website import layout
from loopgt.website import wording
from tests import website_fixture as fixture

_STATIC = (pathlib.Path(__file__).resolve().parents[2] / 'loopgt' / 'website' /
           'static')
_CSS = (_STATIC / 'site.css').read_text()
_SCRIPT = _STATIC / 'site.js'

# Text and what it stands on, by the roles of the variables. Every pair must
# keep a contrast of at least 4.5 to 1 in both themes: text, links, badges,
# the graph (its lines and its labels) and the focus ring.
PAIRS = (
    ('ink', 'page'),
    ('soft', 'page'),
    ('faint', 'page'),
    ('link', 'page'),
    ('link-hover', 'page'),
    ('ink', 'surface'),
    ('soft', 'surface'),
    ('faint', 'surface'),
    ('link', 'surface'),
    ('ink', 'shade'),
    ('soft', 'shade'),
    ('faint', 'shade'),
    ('link', 'shade'),
    ('on-ink', 'ink'),
    ('ink', 'mark'),
    ('green-fg', 'green-bg'),
    ('blue-fg', 'blue-bg'),
    ('grey-fg', 'grey-bg'),
    ('amber-fg', 'amber-bg'),
    ('red-fg', 'red-bg'),
    ('warn-fg', 'warn-bg'),
    ('graph-line', 'canvas'),
    ('ink', 'canvas'),
    ('ink', 'green-bg'),
    ('ink', 'blue-bg'),
    ('ink', 'grey-bg'),
    ('strong-fg', 'strong-bg'),
    ('focus', 'page'),
    ('focus', 'surface'),
    ('focus', 'shade'),
    # The pictures of the method: the words of each row on its band, of
    # each box on its colour, and of the loops on the page.
    ('blue-fg', 'shade'),
    ('green-fg', 'shade'),
    ('violet-fg', 'shade'),
    ('blue-fg', 'page'),
    ('violet-fg', 'page'),
    ('violet-fg', 'violet-bg'),
    ('soft', 'blue-bg'),
    ('soft', 'green-bg'),
    ('soft', 'violet-bg'),
)
_MINIMUM = 4.5

_LIGHT = re.compile(r'^:root \{\n(.*?)^\}', re.M | re.S)
_SYSTEM_DARK = re.compile(
    r'^@media \(prefers-color-scheme: dark\) \{\n'
    r'  :root:not\(\[data-theme="light"\]\) \{\n(.*?)^  \}\n\}', re.M | re.S)
_CHOSEN_DARK = re.compile(r'^:root\[data-theme="dark"\] \{\n(.*?)^\}',
                          re.M | re.S)
_VARIABLE = re.compile(r'--([a-z-]+):\s*([^;]+);')
_LITERAL = re.compile(r'#[0-9a-fA-F]{3,8}\b|\b(?:rgb|rgba|hsl|hsla)\(|'
                      r':\s*(?:white|black|red|green|blue|gray|grey|yellow|'
                      r'orange|purple)\b')
_USED = re.compile(r'var\(--([a-z-]+)\)')
# The variables of the fonts, which both themes share.
_FONTS = ('sans', 'mono', 'serif')


def _variables(block: str) -> dict[str, str]:
    return dict(_VARIABLE.findall(block))


def _colours(block: str) -> dict[str, str]:
    """The colour variables of a block; fonts are no colours."""
    return {
        name: value.strip()
        for name, value in _variables(block).items()
        if name not in _FONTS
    }


def _luminance(colour: str) -> float:
    """Relative luminance (WCAG 2) of #rgb or #rrggbb."""
    digits = colour.lstrip('#')
    if len(digits) == 3:
        digits = ''.join(digit * 2 for digit in digits)
    channels = [int(digits[i:i + 2], 16) / 255 for i in (0, 2, 4)]
    linear = [
        value / 12.92 if value <= 0.04045 else ((value + 0.055) / 1.055)**2.4
        for value in channels
    ]
    return 0.2126 * linear[0] + 0.7152 * linear[1] + 0.0722 * linear[2]


def contrast(first: str, second: str) -> float:
    """Contrast ratio (WCAG 2) of two colours."""
    high, low = sorted((_luminance(first), _luminance(second)), reverse=True)
    return (high + 0.05) / (low + 0.05)


def themes() -> dict[str, dict[str, str]]:
    """The colours of each theme, as the style sheet defines them."""
    return {
        'light': _colours(_LIGHT.search(_CSS).group(1)),
        'dark': _colours(_CHOSEN_DARK.search(_CSS).group(1)),
    }


class ColoursTest(unittest.TestCase):
    """Every colour is a variable with the same role in both themes."""

    def test_contrast_test_works(self):
        self.assertAlmostEqual(contrast('#000', '#fff'), 21)
        self.assertAlmostEqual(contrast('#777', '#777'), 1)
        self.assertAlmostEqual(contrast('#767676', '#ffffff'), 4.54, places=2)

    def test_both_themes_define_the_same_variables(self):
        found = themes()
        self.assertEqual(set(found['light']), set(found['dark']))
        system = _colours(_SYSTEM_DARK.search(_CSS).group(1))
        self.assertEqual(system, found['dark'])
        self.assertIn('color-scheme: light', _LIGHT.search(_CSS).group(1))
        self.assertIn('color-scheme: dark', _CHOSEN_DARK.search(_CSS).group(1))

    def test_no_colour_outside_the_variables(self):
        rest = _CSS
        for pattern in (_LIGHT, _SYSTEM_DARK, _CHOSEN_DARK):
            rest = pattern.sub('', rest, count=1)
        rest = re.sub(r'/\*.*?\*/', '', rest, flags=re.S)
        self.assertEqual(_LITERAL.findall(rest), [])
        defined = set(themes()['light']) | set(_FONTS)
        self.assertEqual(set(_USED.findall(rest)) - defined, set())
        self.assertEqual(
            set(themes()['light']) - set(_USED.findall(rest)), set(),
            'a variable that no rule uses')

    def test_every_pair_has_contrast_in_both_themes(self):
        for name, colours in themes().items():
            for text, ground in PAIRS:
                with self.subTest(theme=name, text=text, ground=ground):
                    self.assertGreaterEqual(
                        contrast(colours[text], colours[ground]), _MINIMUM)


class PageTest(fixture.SiteTestCase):
    """The pages load the theme without a flash and without a new request."""

    def test_head_loads_the_script_without_defer_and_nothing_inline(self):
        files = build.files(self.corpus())
        self.assertEqual(
            sorted(path for path in files
                   if not path.endswith(('.html', '.xml', '.json', '.md',
                                         '.txt'))),
            ['favicon.svg', 'site.css', 'site.js', 'virgil.woff2'])
        for path, content in files.items():
            if not path.endswith('.html'):
                continue
            with self.subTest(path=path):
                head = content[:content.index('</head>')]
                scripts = re.findall(r'<script([^>]*)>(.*?)</script>', head,
                                     re.S)
                self.assertEqual(len(scripts), 1)
                attributes, body = scripts[0]
                self.assertEqual(body, '')
                self.assertNotIn('defer', attributes)
                self.assertNotIn('async', attributes)
                self.assertRegex(
                    attributes, f'src="(?:(\\.\\./)*|'
                    f'{re.escape(wording.pages_url())})site\\.js"')
                self.assertEqual(len(re.findall('<script', content)), 1)
                self.assertNotIn('<img', content)
                self.assertNotIn(' style=', content)
                self.assertIn('content="' +
                              layout._POLICY.replace("'", '&#x27;') + '"', head)  # pylint: disable=protected-access

    def test_the_header_has_a_theme_button_that_starts_hidden(self):
        page = build.files(self.corpus())['index.html']
        button = re.search(r'<button[^>]*class="theme"[^>]*>[^<]*</button>',
                           page).group(0)
        self.assertIn(' hidden', button)
        self.assertIn('type="button"', button)
        for name, label in wording.THEMES.items():
            self.assertIn(f'data-{name}="{label}"', button)


@unittest.skipUnless(shutil.which('node'), 'node is not installed')
class ScriptTest(unittest.TestCase):
    """The script applies the chosen theme at once and keeps a new choice."""

    _HARNESS = """
const stored = JSON.parse(process.argv[2]);
const storage = new Map(Object.entries(stored));
globalThis.localStorage = {
  getItem: (key) => storage.has(key) ? storage.get(key) : null,
  setItem: (key, value) => storage.set(key, String(value)),
  removeItem: (key) => storage.delete(key),
};
const listeners = [];
const button = {hidden: true, textContent: '', dataset: {
  system: 'Theme: system', light: 'Theme: light', dark: 'Theme: dark'},
  addEventListener: (kind, listener) => listeners.push(listener)};
const root = {dataset: {}};
let shownAtLoad = null;
globalThis.location = {search: ''};
globalThis.document = {
  documentElement: root,
  readyState: 'loading',
  addEventListener: (kind, listener) => {
    shownAtLoad = root.dataset.theme || 'system';
    listener();
  },
  querySelector: (selector) => selector === 'button.theme' ? button : null,
  querySelectorAll: () => [],
  getElementById: () => null,
};
require(process.argv[1]);
const seen = [[shownAtLoad, button.hidden, button.textContent]];
for (let i = 0; i < 3; i++) {
  listeners[0]();
  seen.push([root.dataset.theme || 'system', button.textContent,
             storage.get('theme') || null]);
}
console.log(JSON.stringify(seen));
"""

    def _run(self, stored: dict) -> list:
        done = subprocess.run(
            ['node', '-e', self._HARNESS,
             str(_SCRIPT),
             json.dumps(stored)],
            capture_output=True,
            text=True,
            check=True,
            timeout=60)
        return json.loads(done.stdout)

    def test_a_stored_choice_applies_before_the_document_is_ready(self):
        seen = self._run({'theme': 'dark'})
        self.assertEqual(seen[0], ['dark', False, 'Theme: dark'])
        # The button goes on to system, light and dark, and keeps each.
        self.assertEqual(seen[1:], [['system', 'Theme: system', None],
                                    ['light', 'Theme: light', 'light'],
                                    ['dark', 'Theme: dark', 'dark']])

    def test_without_a_choice_the_system_decides(self):
        seen = self._run({'theme': 'purple'})
        self.assertEqual(seen[0], ['system', False, 'Theme: system'])
        self.assertEqual(seen[1], ['light', 'Theme: light', 'light'])


if __name__ == '__main__':
    unittest.main()
