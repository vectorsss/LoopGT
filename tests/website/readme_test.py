"""Tests for the pictures of the README."""

import pathlib
import re
import unittest
import xml.etree.ElementTree

from loopgt.website import readme

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
_SVG = '{http://www.w3.org/2000/svg}'


class ReadmeTest(unittest.TestCase):
    """The pictures of the README, one file for each theme of GitHub."""

    def test_the_files_are_what_the_code_draws(self):
        for path, content in readme.pictures().items():
            with self.subTest(path=path):
                # readme.write(root) writes them again.
                self.assertEqual((_REPO_ROOT / path).read_text(), content)

    def test_the_readme_chooses_each_picture_by_theme(self):
        text = (_REPO_ROOT / 'README.md').read_text()
        names = {
            path.rsplit('/', 1)[1].rsplit('-', 1)[0]
            for path in readme.pictures()
        }
        self.assertEqual(names, {'loopgt', 'loop', 'roles'})
        for name in names:
            with self.subTest(name=name):
                self.assertRegex(
                    text, r'<source media="\(prefers-color-scheme: dark\)" '
                    f'srcset="{readme.FOLDER}/{name}-dark.svg">\\s*'
                    f'<img alt="[^"]+" src="{readme.FOLDER}/{name}-light.svg"')

    def test_each_picture_holds_its_style_and_its_font(self):
        for theme in readme.THEMES:
            for name in ('loop', 'roles'):
                content = readme.pictures(
                )[f'{readme.FOLDER}/{name}-{theme}.svg']
                with self.subTest(theme=theme, name=name):
                    picture = xml.etree.ElementTree.fromstring(content)
                    self.assertEqual(picture.get('class'), f'sketch {name}')
                    self.assertNotIn('var(--', content)
                    self.assertNotIn('<script', content)
                    self.assertIn('url(data:font/woff2;base64,', content)
                    # The license of the font goes with it.
                    license_ = picture.find(f'{_SVG}metadata').text
                    self.assertIn('Reserved Font Name Virgil', license_)
                    self.assertIn('SIL OPEN FONT LICENSE', license_)
                    # Nothing is loaded from another address.
                    style = picture.find(f'{_SVG}style').text
                    self.assertEqual(re.findall(r'url\((?!data:)', style), [])

    def test_the_themes_differ_and_the_loop_shows_no_numbers(self):
        pictures = readme.pictures()
        light = pictures[f'{readme.FOLDER}/loop-light.svg']
        dark = pictures[f'{readme.FOLDER}/loop-dark.svg']
        self.assertNotEqual(light, dark)
        # The README does not follow the records.
        self.assertNotIn('class="badge"', light)


if __name__ == '__main__':
    unittest.main()
