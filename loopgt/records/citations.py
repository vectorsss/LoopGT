"""When two entries of ``unverified_sources`` name the same source.

Recording a review makes ``unverified_sources`` the list of the sources that
its Reviewer could not read in full (``claim_review``). A review can list a
source twice, in other words. Two entries name the same source if

*   they have the same DOI, where the DOI of an entry is the first one in it:
    an entry starts with its citation and may go on to name other works; or
*   they are the same text apart from case, quotes and punctuation.

A human settles every entry before a result can be ``accepted``. So whatever
is not certainly the same source counts as another one: a duplicate costs its
reader a moment, but a source that is left out goes unread.
"""

from collections.abc import Iterable
import re
import unicodedata

# A DOI contains no space; the other characters delimit it in running text.
# Angle brackets and parentheses do occur in DOIs.
_DOI = re.compile(r'(?<![0-9A-Za-z.])10\.\d{4,9}(?:\.\d+)*/[^\s"“”‘’`\[\]|]+')
_AFTER_DOI = '.,;:!?*_\''
_BRACKETS = ('()', '<>', '{}')
# Quotes outside Unicode's punctuation categories.
_QUOTES = '`´'


def doi(text: str) -> str | None:
    """Returns the first DOI in a text, in lower case, or None.

    Punctuation after the DOI and a closing bracket that the DOI does not
    open, as in a Markdown link, are not part of it.
    """
    match = _DOI.search(text)
    if match is None:
        return None
    found, last = match.group(), ''
    while found != last:
        last = found
        found = found.rstrip(_AFTER_DOI)
        for opening, closing in _BRACKETS:
            if (found.endswith(closing) and
                    found.count(closing) > found.count(opening)):
                found = found[:-1]
    return None if found.endswith('/') else found.lower()


def normalise(text: str) -> str:
    """Returns a citation without case, quotes, punctuation and extra space."""
    kept = ''.join(' ' if unicodedata.category(char).startswith('P') or char in
                   _QUOTES else char for char in text)
    return ' '.join(kept.casefold().split())


def same_source(first: str, second: str) -> bool:
    """Whether two entries name the same source (module docstring)."""
    if first == second:
        return True
    identifier = doi(first)
    if identifier is not None and identifier == doi(second):
        return True
    citation = normalise(first)
    return bool(citation) and citation == normalise(second)


def distinct(entries: Iterable[str]) -> list[str]:
    """Returns the entries, in order, that name a source no earlier one does."""
    found: list[str] = []
    for entry in entries:
        if not any(same_source(entry, other) for other in found):
            found.append(entry)
    return found
