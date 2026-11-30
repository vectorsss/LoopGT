"""Small text helpers of the site."""

from collections.abc import Iterable
import re
import unicodedata

_SEPARATORS = re.compile(r'[^a-z0-9]+')


def fold(text: str) -> str:
    """Returns a text as lower-case words without accents and punctuation.

    The papers are compared, and the search index is written, in this form.
    ``static/site.js`` folds a query in the same way (``normalise``).
    """
    plain = ''.join(char for char in unicodedata.normalize('NFKD', text)
                    if not unicodedata.combining(char))
    kept = ''.join(char if char.isalnum() else ' ' for char in plain.lower())
    return ' '.join(kept.split())


def slug(text: str) -> str:
    """Returns a text as ASCII words joined by hyphens; may be empty."""
    return _SEPARATORS.sub('-', fold(text)).strip('-')


def one_line(text: str) -> str:
    """Returns a text with every run of white space as one space."""
    return ' '.join(text.split())


def listing(items: Iterable[str]) -> str:
    """Joins items as "a", "a and b" or "a, b and c"."""
    found = list(items)
    if len(found) < 2:
        return ''.join(found)
    return f'{", ".join(found[:-1])} and {found[-1]}'


def count(number: int, singular: str, plural: str | None = None) -> str:
    """Returns a number with its noun: "1 result", "2 results"."""
    noun = singular if number == 1 else plural or f'{singular}s'
    return f'{number} {noun}'
