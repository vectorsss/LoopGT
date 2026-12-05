"""The imports of a Lean file, read as Lean reads its header.

A Lean file starts with its header: an optional ``module``, an optional
``prelude`` and import commands, each ``import`` with the modifiers
``public``, ``private`` or ``meta`` before it, ``all`` after it, and one
module name. Whitespace, line comments ``--`` and block comments ``/- -/``,
which nest, may stand anywhere between them, a block comment followed by an
import on the same line included. A doc comment ``/--`` or ``/-!`` is a
command, as is anything else, and ends the header: Lean reads no import
after it.

``header_imports`` reads the header that way. ``scanned_imports`` finds every
``import`` in the whole text as the Lean lint of the gate does
(``ci/gate/lean_lint.py``), comments and strings included. A module that the
scan finds and the header does not is a sign that the reader and Lean
disagree, and the caller refuses the file (``seal.module_imports``) rather
than trust either.

This module reads text only. ``seal`` turns modules into files and units.
"""

import re

# Lean's keywords of the header.
MODULE = 'module'
PRELUDE = 'prelude'
IMPORT = 'import'
ALL = 'all'
MODIFIERS = frozenset({'public', 'private', 'meta'})
_KEYWORDS = frozenset({MODULE, PRELUDE, IMPORT, ALL, *MODIFIERS})
# A name: components separated by dots, each an identifier or «escaped».
_COMPONENT = r"(?:«[^»\n]*»|[^\W\d][\w'!?]*)"
_NAME = re.compile(rf'{_COMPONENT}(?:\.{_COMPONENT})*')
# An import command anywhere in a text, as the gate's lint finds it.
_IMPORT = re.compile(r"(?<![\w'])import\s+(?:all\s+)?([^\s]+)")


def _block_end(text: str, start: int) -> int | None:
    """Returns where a block comment that opened before ``start`` ends.

    Block comments nest, as in Lean: every ``/-`` inside opens one more.

    Returns:
        The position after its ``-/``, or None if it does not end.
    """
    depth = 1
    position = start
    while position < len(text):
        pair = text[position:position + 2]
        if pair == '-/':
            depth -= 1
            position += 2
            if depth == 0:
                return position
        elif pair == '/-':
            depth += 1
            position += 2
        else:
            position += 1
    return None


def _tokens(text: str) -> list[str]:
    """Splits the start of a text into names, skipping what Lean skips.

    Returns:
        The names in order, up to the first doc comment, unterminated block
        comment or character that starts no name.
    """
    found = []
    position = 0
    while position < len(text):
        char = text[position]
        if char.isspace():
            position += 1
        elif text.startswith('--', position):
            end = text.find('\n', position)
            position = len(text) if end < 0 else end + 1
        elif text.startswith(('/--', '/-!'), position):
            break  # A doc comment is a command.
        elif text.startswith('/-', position):
            end = _block_end(text, position + 2)
            if end is None:
                break
            position = end
        else:
            match = _NAME.match(text, position)
            if match is None:
                break
            found.append(match.group(0))
            position = match.end()
    return found


def normal(name: str) -> str:
    """Returns a module name without the «» around its components."""
    return name.replace('«', '').replace('»', '')


def header_imports(text: str) -> list[str]:
    """Returns the modules that the header of a Lean file imports.

    Args:
        text: The file's text.

    Returns:
        The imported modules, in order, as Lean reads them (module
        docstring).
    """
    tokens = _tokens(text)
    position = 0
    for keyword in (MODULE, PRELUDE):
        if tokens[position:position + 1] == [keyword]:
            position += 1
    found = []
    while position < len(tokens):
        while position < len(tokens) and tokens[position] in MODIFIERS:
            position += 1
        if tokens[position:position + 1] != [IMPORT]:
            break
        position += 1
        if tokens[position:position + 1] == [ALL]:
            position += 1
        if position >= len(tokens) or tokens[position] in _KEYWORDS:
            break
        found.append(normal(tokens[position]))
        position += 1
    return found


def scanned_imports(text: str) -> list[str]:
    """Returns every module that an ``import`` anywhere in a text names.

    Args:
        text: The file's text.

    Returns:
        The names after each ``import`` (and ``all``), in order, each cut
        to the name it starts with.
    """
    found = []
    for match in _IMPORT.finditer(text):
        name = _NAME.match(match.group(1))
        if name is not None:
            found.append(normal(name.group(0)))
    return found
