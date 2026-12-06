"""Tests for the reader of Lean imports, and against Lean's own parser.

The second part runs Lean's parser of headers (``Lean.Parser.parseHeader``,
the one that ``lean`` imports by) on many files and compares it with the
reader, which reads the same files as the core does
(``seal.module_imports``). It is skipped where the repository's toolchain
is not installed.
"""

import json
import os
import pathlib
import random
import shutil
import subprocess
import tempfile
import unittest

from loopgt.core import lean_imports
from loopgt.core import seal

_REPOSITORY = pathlib.Path(__file__).resolve().parents[2]
_LIBRARY = 'LoopGT'
_TIMEOUT_SECONDS = 600


def _read(text: str) -> list[str]:
    return lean_imports.library_imports(text, _LIBRARY)


class CommentTest(unittest.TestCase):
    """Comments and whitespace, skipped as Lean v4.36 skips them."""

    def test_the_character_after_a_comment_s_opening_is_skipped(self):
        # Lean reads "/-/-/" as one comment: the "/" after "/-" is skipped,
        # and "-/" closes it.
        for comment in ('/-/-/', '/-x-/', '/-/ c -/', '/- /- n -/ -/',
                        '/--/-/'):
            with self.subTest(comment=comment):
                if comment.startswith('/--'):
                    # A doc comment ends the header.
                    with self.assertRaisesRegex(lean_imports.Unreadable,
                                                'outside its header'):
                        _read(f'module\n{comment} import LoopGT.A\n')
                    continue
                self.assertEqual(
                    _read(f'module\n\n{comment} public import LoopGT.A\n'),
                    ['LoopGT.A'])

    def test_a_comment_between_import_and_its_module(self):
        for text in ('module\n/-/-/ public import/-/-/ LoopGT.X\n',
                     'module\npublic import /-/-/LoopGT.X\n',
                     'module\npublic import all/-/-/LoopGT.X\n',
                     'module\npublic/-/-/import LoopGT.X\n',
                     'module/-/-/public import LoopGT.X/-/-/\n'):
            with self.subTest(text=text):
                self.assertEqual(_read(text), ['LoopGT.X'])
                self.assertEqual(lean_imports.header_imports(text),
                                 ['LoopGT.X'])

    def test_line_ends(self):
        self.assertEqual(
            _read('module\r\nimport LoopGT.A\r\nimport LoopGT.B\r\n'),
            ['LoopGT.A', 'LoopGT.B'])
        # A carriage return alone is whitespace to Lake, and an error to Lean.
        self.assertEqual(_read('module\rimport LoopGT.A\n'), ['LoopGT.A'])
        # A line comment runs to the next line break.
        self.assertEqual(_read('module\n-- note\rimport Mathlib\nimport A\n'),
                         ['A'])

    def test_a_comment_that_does_not_end_is_unreadable(self):
        for text in ('/- unclosed\nimport LoopGT.X\n',
                     'module\n/-/-\nimport LoopGT.X\n',
                     'module\nimport LoopGT.A\n/-', 'module\n/-x'):
            with self.subTest(text=text):
                with self.assertRaisesRegex(
                        lean_imports.Unreadable,
                        'comment that does not end in its header'):
                    lean_imports.header_imports(text)

    def test_a_comment_that_does_not_end_after_import_is_unreadable(self):
        for text in ('module\nimport Mathlib\n/-! a. -/ -- import /-/- \n',
                     'module\nimport Mathlib\n-- import /- open\n'):
            with self.subTest(text=text):
                with self.assertRaisesRegex(
                        lean_imports.Unreadable,
                        'before a comment that does not end'):
                    _read(text)

    def test_a_tab_where_lean_skips_whitespace_is_unreadable(self):
        with self.assertRaisesRegex(lean_imports.Unreadable,
                                    'tab in its header'):
            _read('module\nimport LoopGT.A\n\timport LoopGT.B\n')
        with self.assertRaisesRegex(lean_imports.Unreadable, 'imports a tab'):
            _read('module\nimport\tLoopGT.A\n')
        # Inside a comment a tab is text, as for Lean.
        self.assertEqual(_read('module\n/-\tnote\t-/\nimport LoopGT.A\n'),
                         ['LoopGT.A'])

    def test_a_doc_comment_ends_the_header(self):
        self.assertEqual(_read('module\n/-! Docs. -/\nimport Mathlib.Order\n'),
                         [])
        self.assertEqual(_read('module\nimport A\n/-- A doc. -/\ndef x := 1\n'),
                         ['A'])


class ScanTest(unittest.TestCase):
    """Every ``import`` keyword of the text, comments and strings included."""

    def test_only_a_plain_name_may_follow_import_anywhere(self):
        for after in ('Mathlib.', '`X`', '(X)', '«A»', 'Mathlib.Order℘', '',
                      '-- c\n', '/-/-'):
            text = f'module\nimport Mathlib\n/-! We import {after} -/\n'
            with self.subTest(after=after):
                with self.assertRaisesRegex(lean_imports.Unreadable,
                                            'not a plain module name'):
                    _read(text)
        # Prose with a plain name after the word is no concern.
        self.assertEqual(
            _read('module\nimport Mathlib\n/-! We import the order. -/\n'),
            ['Mathlib'])

    def test_a_module_of_the_library_outside_the_header_is_refused(self):
        for text in ('module\n/-! Docs. -/\nimport LoopGT.A\n',
                     'module\n/- import LoopGT.A -/\n',
                     'module\ndef s := "import LoopGT.A "\n',
                     'module\n-- import /-/-/ LoopGT.A\n'):
            with self.subTest(text=text):
                with self.assertRaisesRegex(lean_imports.Unreadable,
                                            'outside its header'):
                    _read(text)
        self.assertEqual(_read('module\nimport LoopGT.A\n-- import LoopGT.A\n'),
                         ['LoopGT.A'])

    def test_scanned_imports(self):
        lines = ('module\npublic import all/-/-/LoopGT.A\n', '-- import X.\n',
                 '/-! import /-/- -/\n', '-- import /- open\n')
        text = ''.join(lines)
        starts = [text.index('import', text.index(line)) for line in lines]
        self.assertEqual(lean_imports.scanned_imports(text), [
            lean_imports.Scanned(starts[0], 'LoopGT.A', True),
            lean_imports.Scanned(starts[1], '"X."', False),
            lean_imports.Scanned(starts[2], 'the end of the text', False),
            lean_imports.Scanned(starts[3], 'a comment that does not end',
                                 False),
        ])


class FileTest(unittest.TestCase):
    """A file, read as Lean reads it: every line end as it is."""

    # Lean and Lake run a line comment to the next line break, so the
    # carriage return alone stays in it: the file imports LoopGT.B.
    _HIDING = (b'module\n\npublic import -- a bound \r LoopGT.A\n'
               b'LoopGT.B\n')

    def _write(self, data: bytes) -> pathlib.Path:
        # pylint: disable-next=consider-using-with
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        path = pathlib.Path(directory.name) / 'File.lean'
        path.write_bytes(data)
        return path

    def test_line_ends_are_kept(self):
        path = self._write(b'module\r\n-- a\rb\nimport LoopGT.A\r\n')
        self.assertEqual(lean_imports.read(path),
                         'module\r\n-- a\rb\nimport LoopGT.A\r\n')
        self.assertEqual(seal.module_imports(path), ['LoopGT.A'])

    def test_a_carriage_return_alone_stays_in_a_line_comment(self):
        path = self._write(self._HIDING)
        self.assertEqual(seal.module_imports(path), ['LoopGT.B'])
        self.assertEqual(seal.closure(path.parent, [path.name]),
                         ['lean/LoopGT/B.lean'])

    def test_a_file_that_is_not_utf_8_is_not_read(self):
        with self.assertRaises(UnicodeDecodeError):
            lean_imports.read(self._write(b'module\n\xff\n'))


class ModuleTest(unittest.TestCase):
    """Whether a file is a module: its first token is ``module``."""

    def test_a_module(self):
        for text in ('module\n', 'module', '/- a -/ -- b\n\nmodule\nimport A\n',
                     '/-/-/module--c\n', '\r\nmodule/- -/'):
            with self.subTest(text=text):
                self.assertTrue(lean_imports.is_module(text))

    def test_no_module(self):
        for text in ('', 'import A\nmodule\n', 'module.x\n', "module'\n",
                     'moduleé\n', '/-! Docs. -/\nmodule\n', '/- open\nmodule',
                     '\tmodule\n', '\x0cmodule\n', '\ufeffmodule\n',
                     'prelude\nmodule\n', '«module»\n'):
            with self.subTest(text=text):
                self.assertFalse(lean_imports.is_module(text))


# The pieces of the headers that the comparison with Lean puts together:
# line ends of every kind, a carriage return alone in a line comment, which
# Lean does not end there, form feeds, which are no whitespace for Lean, and
# tabs, which are an error.
_SPACES = (' ', '\n', '\r\n', '\r', '  \n ', '\x0c', '\t')
_COMMENTS = ('/- c -/', '/-/-/', '/-x-/', '/-/ c -/', '/- /- n -/ -/',
             '-- line\n', '/-- doc -/', '/-! mod -/', '/-', '/-/', '/--/',
             '/-\t-/', '/-\n-/', '-- a\r LoopGT.Z\n', '-- c\r', '-- d\r\n',
             '/- \r\x0c -/')
_NAMES = ('LoopGT.A', 'LoopGT.B.C', 'Mathlib', 'A.B', '«LoopGT».A',
          'LoopGT.«A.B»', 'LoopGT.A℘', 'LoopGT.A!', 'LoopGT.A.', "A'", '_x',
          'all', 'import', 'module', 'LoopGT.Aα')
_WORDS = ('module', 'prelude', 'public', 'meta', 'private', 'import', 'all',
          'def x := 1', '#eval 1', 'namespace N', '@[expose]')


def _separator(rng: random.Random) -> str:
    """What stands between two tokens: nothing, whitespace or comments."""
    choice = rng.random()
    if choice < 0.15:
        return ''
    if choice < 0.6:
        return rng.choice(_SPACES[:-1])
    if choice < 0.95:
        return ''.join(
            rng.choice((*_COMMENTS, *_SPACES[:-1]))
            for _ in range(rng.randint(1, 3)))
    return rng.choice(_SPACES)


def _header(rng: random.Random) -> str:
    """A header of the usual form, its parts apart in many ways."""
    parts = []
    if rng.random() < 0.7:
        parts.append('module')
    if rng.random() < 0.2:
        parts.append('prelude')
    for _ in range(rng.randint(0, 4)):
        if rng.random() < 0.5:
            parts.append('public')
        if rng.random() < 0.2:
            parts.append('meta')
        parts.append('import')
        if rng.random() < 0.15:
            parts.append('all')
        parts.append(rng.choice(_NAMES))
    if rng.random() < 0.5:
        parts.append(rng.choice(_WORDS))
    text = _separator(rng)
    for part in parts:
        text += part + _separator(rng)
    return text


# What stands between two tokens of a header that Lean reads.
_GAPS = (' ', '\n', '\r\n', ' \n  ', '/- c -/', '/-/-/', '/-x-/', '/-/ c -/',
         '/- /- n -/ -/', '-- line\n', '/-\t-/', '/-\n-/', '-- a\r LoopGT.Z\n',
         '-- c\r\n', '/- \r\x0c\t -/')
_PLAIN = ('LoopGT.A', 'LoopGT.B.C', 'Mathlib', 'A.B', "A'", '_x', 'LoopGT.A1')


def _readable(rng: random.Random) -> str:
    """A header that Lean reads, with plain names, then a declaration."""

    def gap() -> str:
        return ''.join(rng.choice(_GAPS) for _ in range(rng.randint(1, 3)))

    module = rng.random() < 0.7
    text = gap() + ('module' + gap() if module else '')
    if rng.random() < 0.2:
        text += 'prelude' + gap()
    for _ in range(rng.randint(1, 4)):
        public = module and rng.random() < 0.5
        text += 'public' + gap() if public else ''
        if module and rng.random() < 0.2:
            text += 'meta' + gap()
        text += 'import' + gap()
        if module and not public and rng.random() < 0.3:
            text += 'all' + gap()
        text += rng.choice(_PLAIN) + gap()
    return text + '\ndef x : Nat := 1\n'


def _jumble(rng: random.Random) -> str:
    """Words, names, comments and whitespace in any order."""
    pieces = (*_WORDS, *_NAMES, *_COMMENTS, *_SPACES)
    return ''.join(rng.choice(pieces) for _ in range(rng.randint(1, 10)))


def _cases() -> list[str]:
    rng = random.Random(4036)
    found = [
        'module\n\n/-/-/ public import/-/-/ LoopGT.X\n',
        'module\npublic import/- -/LoopGT.X\n',
        'module\n/-- doc -/ import LoopGT.X\n',
        'prelude\nimport LoopGT.X\n',
        'module\nprelude\npublic import LoopGT.X\n',
        'module\npublic meta import LoopGT.X\n',
        'module\nimport all LoopGT.X\n',
        'import LoopGT.X/-/-/import LoopGT.Y\n',
        'module\r\nimport LoopGT.X\r\n',
        'module\n\npublic import -- the bound \r LoopGT.X\nLoopGT.Y\n',
        'module\npublic import LoopGT.X -- c \r public import LoopGT.Z\n'
        'public import LoopGT.Y\n',
        'module\r\n-- a\r\nimport LoopGT.X\r\n',
        'module\nimport LoopGT.X\x0cimport LoopGT.Y\n',
        'module\n/- \x0c\r -/ import LoopGT.X\n',
        'module\n\rimport LoopGT.X\n',
    ]
    found += [_readable(rng) for _ in range(300)]
    found += [_header(rng) for _ in range(400)]
    found += [_jumble(rng) for _ in range(200)]
    return found


def _toolchain_version() -> str:
    toolchain = (_REPOSITORY / 'lean-toolchain').read_text(encoding='utf-8')
    return toolchain.strip().rsplit(':', 1)[-1].removeprefix('v')


# Prints, for each file, the modules that Lean's parser of headers reads and
# whether the rest of the file parses as commands; or that the header has an
# error.
_PROBE = '''import Lean
open Lean

partial def parsesAll (inputCtx : Parser.InputContext)
    (pmctx : Parser.ParserModuleContext) (mps : Parser.ModuleParserState)
    (messages : MessageLog) : Bool :=
  let (stx, mps, messages) := Parser.parseCommand inputCtx pmctx mps messages
  if messages.hasErrors then false
  else if stx.isOfKind ``Parser.Command.eoi then true
  else if Parser.isTerminalCommand stx then false
  else parsesAll inputCtx pmctx mps messages

def main (files : List String) : IO Unit := do
  let env ← mkEmptyEnvironment
  for file in files do
    let input ← IO.FS.readFile file
    let inputCtx := Parser.mkInputContext input file
    let (header, mps, messages) ← Parser.parseHeader inputCtx
    if messages.hasErrors then
      IO.println (Json.compress (Json.mkObj [("error", Json.bool true)]))
    else
      let imports := Elab.headerToImports header (includeInit := false)
      let names := imports.toList.map fun i => Json.str i.module.toString
      let whole := parsesAll inputCtx { env, options := {} } mps {}
      IO.println (Json.compress (Json.mkObj [("error", Json.bool false),
        ("parses", Json.bool whole), ("imports", Json.arr names.toArray)]))
'''


def _readings(path: pathlib.Path) -> tuple[list[str] | None, ...]:
    """Reads a file's imports as the core reads the file: its header alone
    (``lean_imports.header_imports``), and what ``seal.module_imports``
    trusts; None where it is unreadable."""
    try:
        header = lean_imports.header_imports(lean_imports.read(path))
    except lean_imports.Unreadable:
        header = None
    try:
        trusted = seal.module_imports(path)
    except seal.ImportsUnreadable:
        trusted = None
    return header, trusted


class LeanParserTest(unittest.TestCase):
    """The reader against Lean's own parser of headers, on the same files.

    Wherever Lean parses a whole file without an error and the reader reads
    it, they read the same imports. Where only the header parses, the file
    does not build, and the reader reads at least what Lean reads. Where
    Lean's header has an error the file does not build either, and where
    the reader finds the file unreadable it trusts nothing in it.
    """

    def _read(self, cases: list[str]) -> tuple[list[dict], list[tuple]]:
        """Writes each case to a file and reads it with Lean's parser and
        with the core (``_readings``), or skips the test where the
        repository's toolchain is not installed."""
        if shutil.which('lean') is None:
            raise unittest.SkipTest('Lean is not installed')
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            shutil.copy(_REPOSITORY / 'lean-toolchain', root / 'lean-toolchain')
            version = subprocess.run(['lean', '--version'],
                                     cwd=root,
                                     capture_output=True,
                                     text=True,
                                     check=False)
            wanted = _toolchain_version()
            if version.returncode != 0 or wanted not in version.stdout:
                raise unittest.SkipTest(f'the toolchain {wanted} is not '
                                        'installed')
            (root / 'Probe.lean').write_text(_PROBE, encoding='utf-8')
            names = []
            for number, text in enumerate(cases):
                name = f'Case{number}.lean'
                (root / name).write_bytes(text.encode('utf-8'))
                names.append(name)
            done = subprocess.run(['lean', '--run', 'Probe.lean', *names],
                                  cwd=root,
                                  env={**os.environ},
                                  capture_output=True,
                                  text=True,
                                  timeout=_TIMEOUT_SECONDS,
                                  check=False)
            readings = [_readings(root / name) for name in names]
        self.assertEqual(done.returncode, 0, done.stderr)
        return [json.loads(line) for line in done.stdout.splitlines()], readings

    def test_the_reader_reads_what_lean_reads(self):
        cases = _cases()
        verdicts, readings = self._read(cases)
        self.assertEqual(len(verdicts), len(cases))
        compared = {'header': 0, 'trusted': 0}
        for text, verdict, found in zip(cases, verdicts, readings):
            if verdict['error']:
                continue
            for kind, imports in zip(compared, found):
                if imports is None:
                    continue
                with self.subTest(text=text, kind=kind):
                    if verdict['parses']:
                        compared[kind] += 1
                        self.assertEqual(imports, verdict['imports'])
                    else:
                        self.assertLessEqual(set(verdict['imports']),
                                             set(imports))
        # Enough files that Lean parses are compared.
        self.assertGreater(min(compared.values()), 300, compared)


if __name__ == '__main__':
    unittest.main()
