"""The imports of a Lean file, read as Lean reads its header.

A Lean file starts with its header: an optional ``module``, an optional
``prelude`` and import commands, each ``import`` with the modifiers
``public``, ``private`` or ``meta`` before it, ``all`` after it, and one
module name. Whitespace, line comments ``--`` and block comments ``/- -/``,
which nest, may stand between any two of them, a block comment between
``import`` and its module included. A doc comment ``/--`` or ``/-!`` is a
command, as is anything else, and ends the header: Lean reads no import
after it.

Names
=====

This module reads a module name in one form only, the *plain* one: ASCII
components ``[A-Za-z_][A-Za-z0-9_']*`` separated by dots, followed by
whitespace, a comment or the end of the text. Lean reads more forms, and
some of them name another file than their plain reading would: a component
in ``«»`` may hold dots and line breaks (``LoopGT.«Toy.Setup»`` is the file
``LoopGT/Toy.Setup.lean``), and a component may hold letters beyond ASCII
(``Setup℘`` is ``Setup℘.lean``). So after an ``import`` of the header,
anything but a plain name is ``Unreadable``, whatever module it names.

``header_imports`` reads the header that way. ``library_imports`` also
finds every ``import`` keyword in the whole text, comments and strings
included, as the Lean lint of the gate does (``ci/gate/lean_lint.py``),
skips what follows it as the header does and reads the name there: a module
of the library that the header does not import, or a name that is not plain
and may be one of the library's, is a sign that this module and Lean
disagree about the header, and the file is ``Unreadable`` rather than
trusted. So is such a name in a comment: write a module of the library in a
comment as its header imports it, or not after the word ``import``.

A Lean file can also read other files while it is elaborated, with
``include_str`` or a command that runs code. Those reads are no imports and
this module does not see them: refusing them is the Lean lint's.

This module reads text only. ``units`` turns modules into files and units.
"""

import re

# Lean's keywords of the header.
MODULE = 'module'
PRELUDE = 'prelude'
IMPORT = 'import'
ALL = 'all'
MODIFIERS = frozenset({'public', 'private', 'meta'})
_KEYWORDS = frozenset({MODULE, PRELUDE, IMPORT, ALL, *MODIFIERS})
# Lean's whitespace (``Char.isWhitespace``).
_WHITESPACE = frozenset(' \t\r\n')
# A plain name (module docstring), as far as it is plain.
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
# The keyword ``import`` anywhere in a text: no character of a plain name
# before it, and none of a Lean name after it. Lean's names have more
# characters, so this finds every import that Lean reads, and more.
_IMPORT = re.compile(r"(?<![A-Za-z0-9_'])import(?![A-Za-z0-9_'!?])")
# What opens a component in «».
_ESCAPE = '«'
# How much of a name that is not plain a message shows.
_SHOWN = 60


class Unreadable(ValueError):
    """A file names a module in a way that this module does not read as
    Lean does (module docstring)."""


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


def _skip(text: str, position: int) -> int:
    """Skips the whitespace and comments that Lean skips between tokens.

    Returns:
        Where the next token starts, or a doc comment, which is a command,
        or a block comment that does not end; or the end of the text.
    """
    while position < len(text):
        if text[position] in _WHITESPACE:
            position += 1
        elif text.startswith('--', position):
            end = text.find('\n', position)
            position = len(text) if end < 0 else end + 1
        elif text.startswith('/-', position) and not text.startswith(
            ('/--', '/-!'), position):
            end = _block_end(text, position + 2)
            if end is None:
                return position
            position = end
        else:
            return position
    return position


def _ends(text: str, position: int) -> bool:
    """Whether a name that stops at ``position`` is followed by whitespace,
    a comment or the end of the text."""
    return (position == len(text) or text[position] in _WHITESPACE or
            text.startswith(('--', '/-'), position))


def _name(text: str, position: int) -> tuple[str, bool]:
    """Reads a name at a position.

    Returns:
        The plain part of what stands there, '' if no plain name starts
        there; and whether that part is the whole name: a plain name
        followed by whitespace, a comment or the end of the text.
    """
    match = _NAME.match(text, position)
    if match is None:
        return '', False
    return match.group(0), _ends(text, match.end())


def _shown(text: str, position: int) -> str:
    """The text of a name that is not plain, for a message."""
    found = text[position:].split(maxsplit=1)
    return found[0][:_SHOWN] if found else 'nothing'


def _imported(text: str, position: int) -> tuple[int, str, bool]:
    """Reads what an ``import`` that ends at ``position`` imports.

    It skips whitespace, comments and ``all``, as Lean does.

    Returns:
        Where the name starts, and ``_name`` there.
    """
    position = _skip(text, position)
    name, _ = _name(text, position)
    if name == ALL:
        position = _skip(text, position + len(ALL))
    return (position, *_name(text, position))


def header_imports(text: str) -> list[str]:
    """Returns the modules that the header of a Lean file imports.

    Args:
        text: The file's text.

    Returns:
        The imported modules, in order, as Lean reads them (module
        docstring).

    Raises:
        Unreadable: If an import of the header names its module in another
            form than the plain one, or names none.
    """
    found = []
    position = _skip(text, 0)
    token, _ = _name(text, position)
    for keyword in (MODULE, PRELUDE):
        if token == keyword:
            position = _skip(text, position + len(token))
            token, _ = _name(text, position)
    while True:
        while token in MODIFIERS:
            position = _skip(text, position + len(token))
            token, _ = _name(text, position)
        if token != IMPORT:
            return found
        start, name, plain = _imported(text, position + len(IMPORT))
        if not plain or name in _KEYWORDS:
            raise Unreadable(
                f'imports {_shown(text, start)} in its header, which is not '
                'a plain module name: ASCII letters, digits, "_" and "\'" '
                'between dots, then a space, a comment or the end. Lean may '
                'read another file than the name seems to say')
        found.append(name)
        position = _skip(text, start + len(name))
        token, _ = _name(text, position)


def scanned_imports(text: str) -> list[str]:
    """Returns what every ``import`` keyword of a text is followed by.

    It finds the keyword anywhere, comments and strings included, and reads
    what follows it as ``header_imports`` does.

    Args:
        text: The file's text.

    Returns:
        For each keyword, in order, the name after it if that is plain;
        otherwise the text there up to the next whitespace.
    """
    found = []
    for match in _IMPORT.finditer(text):
        start, name, plain = _imported(text, match.end())
        found.append(name if plain else _shown(text, start))
    return found


def _in_library(name: str, library: str) -> bool:
    """Whether a plain name, or the plain start of a name, is a module of
    the library, as far as Lean's reading of it can be told."""
    return name.split('.')[0] == library


def library_imports(text: str, library: str) -> list[str]:
    """Returns the modules that a Lean file's header imports, if the file
    names the library's modules only where and as this module reads them.

    Args:
        text: The file's text.
        library: The first component of the library's modules, such as
            ``LoopGT``.

    Returns:
        The imported modules, in order (``header_imports``).

    Raises:
        Unreadable: If an import of the header is not plain; or an
            ``import`` anywhere else in the text, comments and strings
            included, names a module of the library that the header does
            not import, or is followed by a name that is not plain and may
            be one of the library's: one in ``«»``, or one whose plain start
            is in the library (module docstring).
    """
    found = header_imports(text)
    hidden, unreadable = set(), []
    for match in _IMPORT.finditer(text):
        start, name, plain = _imported(text, match.end())
        if plain:
            if _in_library(name, library) and name not in found:
                hidden.add(name)
        elif (_in_library(name, library) if name else text.startswith(
                _ESCAPE, start)):
            unreadable.append(_shown(text, start))
    if unreadable:
        raise Unreadable(
            f'imports {", ".join(unreadable)}, which may name a module of '
            f'{library} in another form than the plain one: ASCII letters, '
            'digits, "_" and "\'" between dots, then a space, a comment or '
            'the end')
    if hidden:
        raise Unreadable(f'imports {", ".join(sorted(hidden))} outside its '
                         'header, where Lean reads no import')
    return found
