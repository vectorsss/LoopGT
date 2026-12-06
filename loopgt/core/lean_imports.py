"""The imports of a Lean file, read as Lean reads its header.

A Lean file starts with its header: an optional ``module``, an optional
``prelude`` and import commands, each ``import`` with the modifiers
``public``, ``private`` or ``meta`` before it, ``all`` after it, and one
module name. Whitespace, line comments ``--`` and block comments ``/- -/``,
which nest, may stand between any two of them, a block comment between
``import`` and its module included. A doc comment ``/--`` or ``/-!`` is a
command, as is anything else, and ends the header: Lean reads no import
after it.

Whitespace and comments
=======================

This module skips them exactly as Lean v4.36 does, in its parser
(``Lean.Parser.whitespace``) and in the reader of headers that Lake builds
with (``Lean.ParseImports.whitespace``):

*   whitespace is a space, a line break or a carriage return. Lean reads a
    carriage return only before a line break, and Lake anywhere; a tab is
    an error for both;
*   a line comment runs from ``--`` to the end of its line;
*   a block comment starts with ``/-`` and a third character, which is
    never read as part of a ``-/`` or a ``/-``, and ends at the ``-/`` that
    closes it, block comments inside it counted. So ``/-/-/`` is one whole
    comment, and ``/--`` and ``/-!``, whose third character is ``-`` or
    ``!``, open doc comments.

Where Lean cannot go on, at a block comment that does not end or at a tab,
this module does not guess what Lean reads: in the header, and after any
``import``, such a file is ``Unreadable``.

Files
=====

``read`` gives the text of a file as Lean reads it: its bytes decoded as
UTF-8, every line end as it is. Lean drops a carriage return before a line
break and keeps one that stands alone, which this module skips as
whitespace, so both read the same header. A text file of Python would
turn a carriage return that stands alone into a line break, which ends a
line comment that Lean reads on to the next line break: of
``public import -- a <CR> LoopGT.A <LF> LoopGT.B``, Lean imports
``LoopGT.B``, and the text file says ``LoopGT.A``. So whatever reads the
imports of a file reads it with ``read``.

A file is a *module* if its first token, past whitespace and comments, is
``module`` (``is_module``).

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
skips what follows it as the header does and reads the name there. Anything
but a plain name there, and a module of the library that the header does
not import, is a sign that this module and Lean may disagree about the
header, and the file is ``Unreadable`` rather than trusted. So in a comment
too, ``import`` stands only before a plain name, and before a module of the
library only as the header imports it.

A Lean file can also read other files while it is elaborated, with
``include_str`` or a command that runs code. Those reads are no imports and
this module does not see them. The Lean lint refuses ``include_str`` and
its kin in every pull request, and code that runs in the Lean files that
agents write: under the strict rules, in every stage that a pipeline
commits and in every calibration (``ci/gate/lean_lint.py``).

This module reads text and files. ``units`` turns modules into files and
units.
"""

import pathlib
import re
import typing

# Lean's keywords of the header.
MODULE = 'module'
PRELUDE = 'prelude'
IMPORT = 'import'
ALL = 'all'
MODIFIERS = frozenset({'public', 'private', 'meta'})
_KEYWORDS = frozenset({MODULE, PRELUDE, IMPORT, ALL, *MODIFIERS})
# What Lean or Lake skips as whitespace (module docstring), and what both
# refuse there.
_WHITESPACE = frozenset(' \n\r')
_TAB = '\t'
# A plain name (module docstring), as far as it is plain.
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
# The keyword ``import`` anywhere in a text: no character of a plain name
# before it, and none of a Lean name after it. Lean's names have more
# characters, so this finds every import that Lean reads, and more.
_IMPORT = re.compile(r"(?<![A-Za-z0-9_'])import(?![A-Za-z0-9_'!?])")
# How much of a name that is not plain a message shows.
_SHOWN = 60
_PLAIN = ('a plain module name: ASCII letters, digits, "_" and "\'" between '
          'dots, then a space, a comment or the end')


class Unreadable(ValueError):
    """A file names a module in a way that this module does not read as
    Lean does (module docstring)."""


class Scanned(typing.NamedTuple):
    """An ``import`` keyword of a text, and what follows it.

    Attributes:
        position: Where the keyword starts.
        name: The plain name after it (module docstring), past whitespace,
            comments and ``all``; or, if no plain name stands there, what
            does, for a message.
        plain: Whether a plain name stands there.
    """
    position: int
    name: str
    plain: bool


def _block_end(text: str, start: int) -> int | None:
    """Returns where a block comment ends, read from ``start`` on.

    Block comments nest, as in Lean: every ``/-`` from ``start`` on opens
    one more, and every ``-/`` closes one.

    Returns:
        The position after the ``-/`` that closes it, or None if it does
        not end.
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


def _opens_block(text: str, position: int) -> bool:
    """Whether a block comment that is no doc comment opens at a position."""
    return text.startswith('/-', position) and not text.startswith(
        ('/--', '/-!'), position)


def skip(text: str, position: int) -> int:
    """Skips the whitespace and comments that Lean skips between tokens
    (module docstring).

    Args:
        text: The text.
        position: Where to start.

    Returns:
        Where the next token starts, or a doc comment, which is a command;
        or where Lean cannot go on (``_stuck``); or the end of the text.
    """
    while position < len(text):
        if text[position] in _WHITESPACE:
            position += 1
        elif text.startswith('--', position):
            end = text.find('\n', position)
            position = len(text) if end < 0 else end + 1
        elif _opens_block(text, position):
            # Lean reads the character after "/-" as part of no "-/" or
            # "/-": its comment starts after it.
            end = _block_end(text, position + 3)
            if end is None:
                return position
            position = end
        else:
            return position
    return position


def _stuck(text: str, position: int) -> str:
    """Says why Lean cannot go on where ``skip`` stopped, or ''."""
    if _opens_block(text, position):
        return 'a comment that does not end'
    if text.startswith(_TAB, position):
        return 'a tab'
    return ''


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
    """What stands at a position, for a message: why Lean cannot go on
    there, or the text up to the next whitespace."""
    stuck = _stuck(text, position)
    if stuck:
        return stuck
    found = text[position:].split(maxsplit=1)
    return f'"{found[0][:_SHOWN]}"' if found else 'the end of the text'


def _imported(text: str, position: int) -> tuple[int, str, bool]:
    """Reads what an ``import`` that ends at ``position`` imports.

    It skips whitespace, comments and ``all``, as Lean does.

    Returns:
        Where the name starts, and ``_name`` there.
    """
    position = skip(text, position)
    name, plain = _name(text, position)
    if name == ALL and plain:
        position = skip(text, position + len(ALL))
    return (position, *_name(text, position))


def _next(text: str, position: int) -> tuple[int, str]:
    """Skips to the next token of the header and reads it.

    Returns:
        Where it starts, and its plain part ('' if none).

    Raises:
        Unreadable: If Lean cannot go on there (``_stuck``).
    """
    position = skip(text, position)
    stuck = _stuck(text, position)
    if stuck:
        raise Unreadable(f'has {stuck} in its header, where Lean stops '
                         'reading it')
    return position, _name(text, position)[0]


def header_imports(text: str) -> list[str]:
    """Returns the modules that the header of a Lean file imports.

    Args:
        text: The file's text.

    Returns:
        The imported modules, in order, as Lean reads them (module
        docstring).

    Raises:
        Unreadable: If an import of the header names its module in another
            form than the plain one, or names none; or if a comment that
            does not end, or a tab, stands in the header.
    """
    found = []
    position, token = _next(text, 0)
    for keyword in (MODULE, PRELUDE):
        if token == keyword:
            position, token = _next(text, position + len(token))
    while True:
        while token in MODIFIERS:
            position, token = _next(text, position + len(token))
        if token != IMPORT:
            return found
        start, name, plain = _imported(text, position + len(IMPORT))
        if not plain or name in _KEYWORDS:
            raise Unreadable(f'imports {_shown(text, start)} in its header, '
                             f'which is not {_PLAIN}. Lean may read another '
                             'file than the name seems to say')
        found.append(name)
        position, token = _next(text, start + len(name))


def is_module(text: str) -> bool:
    """Whether a Lean file is a module (module docstring, "Files").

    Args:
        text: The file's text.

    Returns:
        True if its first token, past whitespace and comments, is
        ``module``, followed by whitespace, a comment or the end of the
        text.
    """
    return _name(text, skip(text, 0)) == (MODULE, True)


def read(path: pathlib.Path) -> str:
    """Returns the text of a Lean file as Lean reads it (module docstring,
    "Files").

    Args:
        path: The file.

    Returns:
        Its bytes decoded as UTF-8, every line end as it is.

    Raises:
        OSError: If the file cannot be read.
        UnicodeDecodeError: If it is not UTF-8 text.
    """
    return path.read_bytes().decode('utf-8')


def scanned_imports(text: str) -> list[Scanned]:
    """Returns every ``import`` keyword of a text, with what follows it.

    It finds the keyword anywhere, comments and strings included, and reads
    what follows it as ``header_imports`` does.

    Args:
        text: The file's text.

    Returns:
        One ``Scanned`` per keyword, in order.
    """
    found = []
    for match in _IMPORT.finditer(text):
        start, name, plain = _imported(text, match.end())
        found.append(
            Scanned(match.start(), name if plain else _shown(text, start),
                    plain))
    return found


def _in_library(name: str, library: str) -> bool:
    """Whether a plain name is a module of the library."""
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
        Unreadable: If ``header_imports`` raises it; if an ``import``
            anywhere in the text, comments and strings included, is
            followed by anything but a plain name; or if one names a module
            of the library that the header does not import (module
            docstring).
    """
    found = header_imports(text)
    scanned = scanned_imports(text)
    unreadable = [item.name for item in scanned if not item.plain]
    if unreadable:
        raise Unreadable(
            f'has "{IMPORT}" before {", ".join(unreadable)}, which is not '
            f'{_PLAIN}. Lean may read an import there that the seals do not '
            f'see: write "{IMPORT}" only before a plain module name, in '
            'comments too')
    hidden = sorted({
        item.name
        for item in scanned
        if _in_library(item.name, library) and item.name not in found
    })
    if hidden:
        raise Unreadable(f'imports {", ".join(hidden)} outside its header, '
                         'where Lean reads no import')
    return found
