"""The pictures of the README, one file for each theme of GitHub.

GitHub removes an ``<svg>`` written in Markdown and an image given by a
``data:`` address, so each picture of the README is a file of its own,
``docs/images/<name>-<theme>.svg``, that a ``<picture>`` element chooses by
theme. Each file holds what it needs: its style, with the colours of its
theme put in, and the font of its words, with the font's license. The
pictures are those of the site (``wordmark``, ``loop_figure``,
``roles_figure``), drawn by the same code; the loop shows no numbers, so
that the README does not follow the records.

``write`` writes them all again; a test checks that the files are what
``pictures`` gives.
"""

import base64
import pathlib
import re

from loopgt.website import layout
from loopgt.website import loop_figure
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import roles_figure
from loopgt.website import wordmark

THEMES = ('light', 'dark')
FOLDER = 'docs/images'
_STATIC = pathlib.Path(__file__).resolve().parent / 'static'
# Where the style sheet sets the colours of each theme, and where its rules
# for the pictures of the method start; they run to its end.
_THEME_BLOCKS = {
    'light':
        re.compile(r'^:root \{\n(.*?)^\}', re.M | re.S),
    'dark':
        re.compile(r'^:root\[data-theme="dark"\] \{\n(.*?)^\}', re.M | re.S),
}
_PICTURES_START = '/* The pictures of the method'
_VARIABLE = re.compile(r'var\(--([\w-]+)\)')


def _colours(css: str, theme: str) -> dict[str, str]:
    """Returns the value of each variable of the style sheet in a theme."""
    block = _THEME_BLOCKS[theme].search(css).group(1)
    return dict(re.findall(r'--([\w-]+): ([^;]+);', block))


def _style(theme: str) -> str:
    """Returns the rules of the pictures of the method for one theme, with
    the font in them."""
    css = (_STATIC / layout.STYLE).read_text(encoding='utf-8')
    colours = _colours(css, theme)
    rules = css[css.index(_PICTURES_START):]
    rules = _VARIABLE.sub(lambda found: colours[found.group(1)], rules)
    font = base64.b64encode((_STATIC / layout.FONT).read_bytes()).decode()
    return rules.replace(f'url("{layout.FONT}")',
                         f'url(data:font/woff2;base64,{font})')


def _standalone(picture: markup.Html, theme: str) -> str:
    """Returns a picture of the site as a file of its own."""
    _, _, width, height = picture[picture.index('viewBox="') +
                                  9:].split('"')[0].split()
    head = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" '
            f'height="{height}" ')
    opening = picture.index('>') + 1
    license_ = (_STATIC / layout.FONT_LICENSE).read_text(encoding='utf-8')
    inside = el('metadata', license_) + el('style', markup.Html(_style(theme)))
    return (head + picture[len('<svg '):opening] + inside + picture[opening:] +
            '\n')


def pictures() -> dict[str, str]:
    """Returns each picture of the README by its path in the repository."""
    found = {}
    for theme in THEMES:
        found[f'{FOLDER}/loopgt-{theme}.svg'] = wordmark.readme(theme)
        found[f'{FOLDER}/loop-{theme}.svg'] = _standalone(
            loop_figure.svg(), theme)
        found[f'{FOLDER}/roles-{theme}.svg'] = _standalone(
            roles_figure.svg(), theme)
    return found


def write(root: pathlib.Path) -> None:
    """Writes the pictures of the README into the repository at root."""
    for path, content in pictures().items():
        (root / path).write_text(content, encoding='utf-8')
