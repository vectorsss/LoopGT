"""Finds internal links of a built site that lead nowhere.

It also finds what a page may not have: something that the browser would load
from another host. A full address on the site's own host, which the page for
a missing address uses (``layout.Page.absolute``), is a path of the site.
"""

import html.parser
import pathlib
import posixpath
import urllib.parse

from loopgt.website import wording

# The attributes by which a page loads something, by tag.
_LOADS = {
    ('link', 'href'),
    ('script', 'src'),
    ('img', 'src'),
    ('iframe', 'src'),
    ('source', 'src'),
    ('form', 'action'),
}
_LINKS = _LOADS | {('a', 'href')}


class _Page(html.parser.HTMLParser):
    """Collects the links and the ids of a page."""

    def __init__(self):
        super().__init__()
        self.links: list[tuple[str, str, str]] = []
        self.ids: set[str] = set()

    def handle_starttag(self, tag: str, attrs: list) -> None:
        for name, value in attrs:
            if name == 'id':
                self.ids.add(value)
            elif (tag, name) in _LINKS and value is not None:
                self.links.append((tag, name, value))

    def error(self, message: str) -> None:
        """Required by the base class on Python 3.10."""
        raise ValueError(message)


def _read(path: pathlib.Path) -> _Page:
    page = _Page()
    page.feed(path.read_text(encoding='utf-8'))
    return page


def broken(out: pathlib.Path) -> list[str]:
    """Checks the links of every page of a site.

    Args:
        out: The directory of the site.

    Returns:
        One message per link to a page or an id that is not there, and per
        thing that a page loads from another host.
    """
    pages = {
        path.relative_to(out).as_posix(): _read(path)
        for path in sorted(out.rglob('*.html'))
    }
    files = {
        path.relative_to(out).as_posix()
        for path in out.rglob('*')
        if path.is_file()
    }
    found = []
    site = wording.pages_url()
    for name, page in pages.items():
        for tag, attribute, address in page.links:
            own = address.startswith(site)
            parts = urllib.parse.urlsplit(
                address[len(site):] if own else address)
            if parts.scheme or parts.netloc:
                if (tag, attribute) in _LOADS:
                    found.append(f'{name}: loads {address}')
                continue
            target = name
            if own:
                target = posixpath.normpath(
                    urllib.parse.unquote(parts.path) or 'index.html')
            elif parts.path:
                target = posixpath.normpath(
                    posixpath.join(posixpath.dirname(name),
                                   urllib.parse.unquote(parts.path)))
            if target not in files:
                found.append(f'{name}: no page {address}')
            elif (parts.fragment and target in pages and urllib.parse.unquote(
                    parts.fragment) not in pages[target].ids):
                found.append(f'{name}: no id for {address}')
    return found
