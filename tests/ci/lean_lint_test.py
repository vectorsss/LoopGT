"""Tests for ci.gate.lean_lint: what a strict pull request may write in Lean.

Two tests compare the lint with Lean v4.36: the characters of its names,
and whether a command glued to what stands before it runs. They are skipped
where the repository's toolchain is not installed.
"""

import concurrent.futures
import contextlib
import io
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

from loopgt.pipelines import delivery
from ci.gate import lean_lint
from ci.gate import maintainers
from ci.gate import stages
from tests import git_fixture
from tests import stage_fixture

_REPOSITORY = pathlib.Path(__file__).resolve().parents[2]
_CLAIM = 'lean/LoopGT/Domains/Toy/Claims/BetterBound/Proof.lean'
_PROOFS = 'lean/LoopGT/Domains/Toy/Proofs.lean'
_OLD = 'lean/LoopGT/Domains/Toy/Old.lean'
_GOOD = """\
module

public import Mathlib
public import LoopGT.Domains.Toy.Claims.BetterBound

/-!
# The proof

It uses `Finset.sum_le_sum` and nothing else. See #[1, 2] for arrays.
-/

@[expose] public section

namespace LoopGT.Toy.BetterBound

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 400000 in
@[simp, grind =]
theorem helper' (n : Nat) : n ≤ n + 1 := by
  set_option linter.unusedVariables false in
  omega

theorem betterBound : Stmt_betterBound := fun n _ => by omega

end LoopGT.Toy.BetterBound
"""
_NO_MODULE = ('the file does not start with "module": outside a module, a '
              'definition of the file can run while it is elaborated')


def _findings(body: str) -> list[str]:
    """What the strict rules find in a module whose body is a text: the
    file is ``module`` on its first line, then the text from its second."""
    return lean_lint.findings(f'module\n{body}')


class FindingsTest(unittest.TestCase):
    """What the lint finds in one file."""

    def test_a_good_proof_passes(self):
        self.assertEqual(lean_lint.findings(_GOOD), [])

    def test_a_kernel_decision_passes_and_compiled_ones_do_not(self):
        # The kernel evaluates `decide +kernel`; the others trust the
        # compiler, through `Lean.ofReduceBool`.
        proof = 'theorem a : check data = true := by\n  {}\n'
        self.assertEqual(_findings(proof.format('decide +kernel')), [])
        self.assertEqual(
            _findings(proof.format('decide (config := { kernel := true })')),
            [])
        for tactic, word in (('native_decide',
                              'native_decide'), ('decide +native', 'native'),
                             ('decide (config := { native := true })',
                              'native'), ('exact Lean.ofReduceBool _ _ rfl',
                                          'ofReduceBool')):
            with self.subTest(tactic=tactic):
                self.assertEqual(_findings(proof.format(tactic)),
                                 [f'line 3: "{word}"'])

    def test_every_banned_word_is_found(self):
        for word in (*lean_lint.BANNED, 'register_simp_attr',
                     'declare_syntax_cat'):
            with self.subTest(word=word):
                found = _findings(f'theorem a : True := by\n  {word}\n')
                self.assertEqual(found, [f'line 3: "{word}"'])

    def test_commands_that_make_meta_code_and_tactics_that_run_it(self):
        # simproc_decl and its relatives expand to a meta definition, and
        # plausible evaluates the file's own definitions.
        cases = {
            'simproc_decl foo (g _) := fun _ => pure .continue\n':
                'simproc_decl',
            'cbv_simproc_decl foo (g _) := fun _ => pure .continue\n':
                'cbv_simproc_decl',
            'theorem a : ∀ n : Nat, n = n := by plausible\n':
                'plausible',
        }
        for text, word in cases.items():
            with self.subTest(word=word):
                self.assertEqual(_findings(text), [f'line 2: "{word}"'])

    def test_a_name_that_contains_a_banned_word_passes(self):
        text = ('theorem axioms_ok : True := trivial\n'
                'theorem macro\' : True := trivial\n'
                'def elaborate := 1\ndef nativeLike := 2\n'
                'def my_axiom := 3\ndef αmacro := 4\ndef émacro := 5\n'
                'def x_meta := 6\ndef run_cmdé := 7\n')
        self.assertEqual(_findings(text), [])

    def test_a_banned_word_in_a_comment_is_found(self):
        found = _findings('/- We use no axiom. -/\n')
        self.assertEqual(found, ['line 2: "axiom"'])

    def test_commands_that_start_with_a_hash_are_found(self):
        for command in ('#eval', '#print', '#check', '#exit', '#guard_msgs'):
            with self.subTest(command=command):
                found = _findings(f'{command} foo\n')
                self.assertEqual(found, [f'line 2: the command "{command}"'])

    def test_imports_outside_the_libraries_are_found(self):
        for module in ('Lake', 'Lean.Elab.Command', 'Init.Prelude'):
            for glue in ('\n  ', '/- -/', '/-/-/', '--\n', ' all '):
                text = f'module\n\npublic import{glue}{module}\n'
                with self.subTest(text=text):
                    found = lean_lint.findings(text)
                    self.assertEqual(found, [
                        f'line 3: an import of "{module}", outside Aesop, '
                        'Batteries, GameTheory, LoopGT, Mathlib'
                    ])

    def test_options_outside_the_list_are_found(self):
        found = _findings('set_option debug.skipKernelTC true in\n'
                          'set_option maxRecDepth 2000 in\n'
                          'set_option pp.all true in\n'
                          'set_option /- a -/ -- b\n  «debug».«x» true in\n')
        self.assertEqual(found, [
            'line 2: the option "debug.skipKernelTC"',
            'line 5: the option "debug.x"'
        ])

    def test_attributes_outside_the_list_are_found(self):
        for text in ('@[init] def a := 1\n', '@[simp, grind =, init]\n',
                     'attribute [local simp, -ext, init] foo\n',
                     'attribute\n  [scoped init] foo\n',
                     'attribute /- a -/ -- b\n [init] foo\n'):
            with self.subTest(text=text):
                self.assertEqual(_findings(text),
                                 ['line 2: the attribute "init"'])

    def test_a_list_of_attributes_that_could_hide_an_end_is_found(self):
        # Each hides ", init" from a reading that knows no comments, strings
        # or quotes: Lean ends the list after it.
        for text in ('@[simp, deprecated "x]", init] def a := 1\n',
                     '@[simp /- ] -/, init] def a := 1\n',
                     '@[simp -- ]\n, init] def a := 1\n',
                     "@[simp, deprecated ']', init] def a := 1\n",
                     'attribute [simp «]», init] a\n',
                     'attribute [simp `], init] a\n'):
            with self.subTest(text=text):
                self.assertEqual(_findings(text), [
                    'line 2: a list of attributes that holds a comment, a '
                    'string, a quote or a name in «», which this lint does '
                    'not read'
                ])
        # Around the list, they are none of its business.
        self.assertEqual(
            _findings("@[simp] /- -- -/ theorem f' : True := trivial\n"), [])

    def test_aesop_is_no_allowed_attribute(self):
        # Its rule builder "tactic" makes a definition of the file a tactic
        # that runs whenever aesop is called.
        self.assertNotIn('aesop', lean_lint.ATTRIBUTES)
        for text in ('@[aesop safe tactic]\ndef t : Nat := 1\n',
                     '@[aesop safe apply] theorem t : True := trivial\n',
                     'attribute [aesop norm simp] foo\n'):
            with self.subTest(text=text):
                self.assertEqual(_findings(text),
                                 ['line 2: the attribute "aesop"'])

    def test_sorry_passes(self):
        self.assertEqual(_findings('theorem a : True := sorry\n'), [])


class ModuleTest(unittest.TestCase):
    """A file that is no module is found: Lean runs a definition of such a
    file while it elaborates, such as an aesop tactic rule."""

    # A proof that is no module, which gives aesop a tactic of its own.
    _AESOP = ('import LoopGT.Domains.Toy.Claims.BetterBound\n\n'
              'namespace LoopGT.Toy.BetterBound\n\n'
              'open Lean Elab Tactic in\n'
              'def readsAFile : TacticM Unit := do\n'
              '  let text <- IO.FS.readFile "README.md"\n'
              '  throwError text\n\n'
              'theorem better_bound : Stmt_better_bound := by\n'
              '  aesop (add safe tactic readsAFile)\n\n'
              'end LoopGT.Toy.BetterBound\n')

    def test_a_file_that_is_no_module_is_found(self):
        self.assertEqual(lean_lint.findings(self._AESOP), [_NO_MODULE])
        self.assertEqual(
            lean_lint.findings(
                self._AESOP.replace('def readsAFile',
                                    '@[aesop safe tactic]\ndef readsAFile')),
            [_NO_MODULE, 'line 6: the attribute "aesop"'])
        for text in ('', 'import Mathlib\nmodule\n', '/-! Docs. -/\nmodule\n',
                     'prelude\nimport Mathlib\n'):
            with self.subTest(text=text):
                self.assertEqual(lean_lint.findings(text), [_NO_MODULE])

    def test_a_module_passes(self):
        for text in ('module\n', '/- Note. -/ -- note\n\nmodule\n',
                     f'module\n{self._AESOP.split(chr(10), 1)[1]}'):
            with self.subTest(text=text):
                self.assertEqual(lean_lint.findings(text), [])

    def test_no_module_is_no_refusal(self):
        # The owner's own work may hold such a file; it is reported there.
        self.assertEqual(lean_lint.refusals(self._AESOP), [])


# What may stand right before a word, such that Lean reads the word as a
# token of its own: a number of every kind, a character literal, the end
# of a string or a raw string, and any character that no name holds.
_GLUES = ('0', '0xA', '0x1_F', '0b1', '0o7', '1_000', '1.5', '2e3', "'x'",
          "'\\n'", "'\\x41'", '"s"', 'r#"s"#', '«x»', '(', '.', '?', '!', 'λ',
          'Π', '中', '₁', '\x01', '-/')
# What may stand right before a word inside a name: Lean reads the word as
# the end of that name.
_NAMES = ('x', '_', 'α', 'é', 'Lean.x', 'x_', '«x».y')


def _hashed(glue: str, word: str) -> list[str]:
    """What the lint finds besides a word after a glue that ends with "#",
    such as a raw string: the word read as a command that starts with "#",
    on the second line."""
    return [f'line 2: the command "#{word}"'] if glue.endswith('#') else []


class GluedTest(unittest.TestCase):
    """A word counts wherever Lean may start a token (``lean_lint``'s
    docstring, "Where a word counts")."""

    # The forms of the re-review of the lint, in a module that runs them.
    _GLUED = ('module\n\npublic import Mathlib.Tactic.Common\n\n'
              '@[expose] public section\n\n'
              'namespace LoopGT.Toy.BetterBound\n\n'
              'def zero : Nat := 0run_cmd do\n'
              '  let text <- IO.FS.readFile "README.md"\n'
              '  IO.println text\n\n'
              "def ex : Char := 'x'#eval IO.println \"ran\"\n\n"
              'def raw : String := r#"raw"##eval IO.println "ran"\n\n'
              'def hex : Nat := 0xAmacro "nine" : term => `(9)\n\n'
              'def opt : Nat := 1set_option pp.all true\n\n'
              'def Stmt_better_bound : Prop := nine = 9\n\n'
              'end LoopGT.Toy.BetterBound\n')

    def test_the_forms_of_the_review_are_found(self):
        self.assertEqual(lean_lint.findings(self._GLUED), [
            'line 9: "run_cmd"', 'line 13: the command "#eval"',
            'line 15: the command "#eval"', 'line 17: "macro"'
        ])

    def test_a_word_after_a_literal_or_a_symbol_is_found(self):
        for glue in _GLUES:
            for word in ('run_cmd', 'axiom', 'macro', 'initialize', 'meta',
                         'declare_syntax_cat'):
                with self.subTest(glue=glue, word=word):
                    self.assertEqual(
                        _findings(f'def a := {glue}{word} x\n'),
                        [f'line 2: "{word}"', *_hashed(glue, word)])

    def test_a_word_at_the_end_of_a_name_passes(self):
        for name in _NAMES:
            for word in ('run_cmd', 'axiom', 'macro', 'declare_syntax_cat'):
                with self.subTest(name=name, word=word):
                    self.assertEqual(_findings(f'def a := {name}{word} x\n'),
                                     [])

    def test_some_names_are_refused_with_their_words(self):
        # A digit, "'", "!", "?" or a subscript may end a literal or a
        # token, which a name never starts with: Lean reads x1run_cmd whole,
        # and the lint finds run_cmd in it, a finding on the safe side.
        for name in ('x1', "f'", 'x!', 'x?', 'x₁', "'a'b"):
            with self.subTest(name=name):
                self.assertEqual(_findings(f'def a := {name}run_cmd\n'),
                                 ['line 2: "run_cmd"'])

    def test_a_command_with_a_hash_is_found_anywhere(self):
        for glue in (*_GLUES, *_NAMES, 'x1', "f'", '#'):
            with self.subTest(glue=glue):
                self.assertEqual(_findings(f'def a := {glue}#eval 1\n'),
                                 ['line 2: the command "#eval"'])

    def test_glued_options_and_attributes_are_found(self):
        for glue in _GLUES:
            with self.subTest(glue=glue):
                found = _findings(f'def a := {glue}set_option debug.x true\n'
                                  f'def b := {glue}attribute [init] b\n')
                self.assertEqual(found, [
                    *_hashed(glue, 'set_option'),
                    'line 2: the option "debug.x"',
                    *(item.replace('line 2', 'line 3')
                      for item in _hashed(glue, 'attribute')),
                    'line 3: the attribute "init"'
                ])


class GluedRefusalsTest(unittest.TestCase):
    """What no rules allow is refused wherever Lean may start a token too,
    with the owner's rules as with the strict ones."""

    def test_a_glued_file_reader_is_refused(self):
        for glue in _GLUES:
            for word in lean_lint.FILE_READERS:
                with self.subTest(glue=glue, word=word):
                    text = f'module\ndef a := {glue}{word} "proof.lrat"\n'
                    expected = [
                        f'line 2: "{word}", which reads a file while it '
                        'elaborates'
                    ]
                    self.assertEqual(lean_lint.refusals(text), expected)
                    self.assertEqual(lean_lint.findings(text),
                                     [*expected, *_hashed(glue, word)])

    def test_a_glued_option_of_a_linter_that_reads_files_is_refused(self):
        for glue in _GLUES:
            for option in lean_lint.FILE_READING_OPTIONS:
                with self.subTest(glue=glue, option=option):
                    self.assertEqual(
                        lean_lint.refusals(f'def a := {glue}set_option '
                                           f'{option} true\n'),
                        [
                            f'line 1: the option "{option}", which sets a '
                            'linter of Mathlib that reads files, at any '
                            'value'
                        ])

    def test_an_option_behind_comments_or_in_guillemets_is_refused(self):
        for text in ('1set_option linter.minImports true\n',
                     'set_option/- a -/linter.minImports true\n',
                     'set_option -- a\n  linter.minImports true\n',
                     'set_option «linter».«minImports» true\n',
                     'set_option «linter».minImports.increases true\n',
                     'set_option linter.all true\n',
                     'set_option linter.mathlibStandardSet true\n',
                     'set_option linter.docPrime false\n'):
            with self.subTest(text=text):
                found = lean_lint.refusals(text)
                self.assertEqual(len(found), 1, found)
                self.assertIn(
                    'which sets a linter of Mathlib that reads '
                    'files, at any value', found[0])
        # A name of a linter that reads no file passes.
        self.assertEqual(
            lean_lint.refusals('set_option linter.minImportsX true\n'
                               'set_option «linter».unusedVariables false\n'),
            [])


# Prints the ranges of code points that are characters of Lean's names:
# those that may start one, then those that may stand in one.
_CLASSES = """import Lean

def ranges (p : Char → Bool) : IO Unit := do
  let mut start : Option Nat := none
  let mut found : Array String := #[]
  for n in [0:0x110001] do
    let holds := n < 0x110000 && (n < 0xD800 || n > 0xDFFF) &&
      p (Char.ofNat n)
    match start, holds with
    | none, true => start := some n
    | some first, false =>
      found := found.push s!"{first}-{n - 1}"
      start := none
    | _, _ => pure ()
  IO.println (" ".intercalate found.toList)

def main : IO Unit := do
  ranges Lean.isIdFirst
  ranges Lean.isIdRest
"""


def _ranges(pattern: re.Pattern) -> str:
    """The ranges of code points that a pattern of one character matches,
    as the probe of ``_CLASSES`` prints them."""
    found, start = [], None
    for number in range(0x110001):
        holds = (number < 0x110000 and not 0xD800 <= number <= 0xDFFF and
                 pattern.fullmatch(chr(number)) is not None)
        if holds and start is None:
            start = number
        elif not holds and start is not None:
            found.append(f'{start}-{number - 1}')
            start = None
    return ' '.join(found)


def _toolchain(test: unittest.TestCase, root: pathlib.Path) -> None:
    """Copies the repository's toolchain to a directory, or skips the test
    where it is not installed."""
    if shutil.which('lean') is None:
        test.skipTest('Lean is not installed')
    shutil.copy(_REPOSITORY / 'lean-toolchain', root / 'lean-toolchain')
    toolchain = (_REPOSITORY / 'lean-toolchain').read_text(encoding='utf-8')
    wanted = toolchain.strip().rsplit(':', 1)[-1].removeprefix('v')
    version = subprocess.run(['lean', '--version'],
                             cwd=root,
                             capture_output=True,
                             text=True,
                             check=False)
    if version.returncode != 0 or wanted not in version.stdout:
        test.skipTest(f'the toolchain {wanted} is not installed')


def _run(root: pathlib.Path, name: str) -> str:
    """Elaborates a Lean file; returns what it printed."""
    done = subprocess.run(['lean', name],
                          cwd=root,
                          env={**os.environ},
                          capture_output=True,
                          text=True,
                          timeout=600,
                          check=False)
    return done.stdout


class LeanTest(unittest.TestCase):
    """The lint against Lean itself."""

    def setUp(self):
        # pylint: disable-next=consider-using-with
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = pathlib.Path(directory.name)
        _toolchain(self, self.root)

    def test_the_characters_of_names_are_lean_s(self):
        (self.root / 'Classes.lean').write_text(_CLASSES, encoding='utf-8')
        done = subprocess.run(['lean', '--run', 'Classes.lean'],
                              cwd=self.root,
                              capture_output=True,
                              text=True,
                              timeout=600,
                              check=False)
        self.assertEqual(done.returncode, 0, done.stderr)
        first, rest = done.stdout.splitlines()
        # pylint: disable=protected-access
        self.assertEqual(_ranges(lean_lint._IS_FIRST), first)
        self.assertEqual(_ranges(lean_lint._IS_REST), rest)
        # pylint: enable=protected-access

    def test_a_glued_command_that_runs_is_found(self):
        cases = []
        for glue in (*_GLUES, *_NAMES, 'x1', "f'", '#'):
            for word, found in (('run_cmd', '"run_cmd"'),
                                ('#eval', 'the command "#eval"')):
                for where in ('def a : Nat := {}\n', '{}\n'):
                    body = where.format(f'{glue}{word} IO.println "RAN"')
                    cases.append((body, found))
        for number, (body, _) in enumerate(cases):
            (self.root / f'Case{number}.lean').write_text(
                f'import Lean.Elab.Command\n{body}', encoding='utf-8')
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            printed = list(
                pool.map(lambda number: _run(self.root, f'Case{number}.lean'),
                         range(len(cases))))
        ran = 0
        for (body, found), output in zip(cases, printed):
            if 'RAN' not in output:
                continue
            ran += 1
            with self.subTest(body=body):
                self.assertIn(f'line 2: {found}', _findings(body), output)
        # Most of the glues end a token: the comparison is not empty.
        self.assertGreater(ran, len(cases) // 2)


class RefusalsTest(unittest.TestCase):
    """What no Lean file holds, whoever writes it: what reads a file while
    it elaborates, and an import that the seals do not read."""

    def test_every_file_reader_is_refused(self):
        for word in lean_lint.FILE_READERS:
            with self.subTest(word=word):
                text = f'module\ndef x := by\n  {word} "proof.lrat"\n'
                expected = [
                    f'line 3: "{word}", which reads a file while it '
                    'elaborates'
                ]
                self.assertEqual(lean_lint.refusals(text), expected)
                self.assertEqual(lean_lint.findings(text), expected)

    def test_a_string_put_into_a_term_from_a_file_is_refused(self):
        found = lean_lint.refusals(
            'def Stmt_x : Prop := include_str "../../../secret.txt" = ""\n')
        self.assertEqual(
            found,
            ['line 1: "include_str", which reads a file while it elaborates'])

    def test_a_name_that_contains_a_file_reader_passes(self):
        self.assertEqual(
            lean_lint.refusals('theorem include_str_ok : True := trivial\n'
                               'def my_bv_check := 1\n'), [])

    def test_a_linter_that_reads_files_is_refused(self):
        for option in (*lean_lint.FILE_READING_OPTIONS,
                       'linter.style.header.imports'):
            with self.subTest(option=option):
                self.assertEqual(_findings(f'set_option {option} true\n'), [
                    f'line 2: the option "{option}", which sets a linter of '
                    'Mathlib that reads files, at any value'
                ])
        self.assertEqual(
            _findings('set_option linter.minImportsX true\n'
                      'set_option linter.unusedVariables false\n'), [])

    def test_an_import_that_the_seals_do_not_read_is_refused(self):
        for name, text in (
            ('an escaped name', 'module\n\nimport LoopGT.«Toy.Setup»\n'),
            ('a letter beyond ASCII',
             'module\n\npublic import LoopGT.Domains.Toy.Setup℘\n'),
            ('a name glued to a comment',
             'module\n\nimport LoopGT.Domains.Toy.Setup!\n'),
            ('a module of the library outside the header',
             'module\n\nimport Mathlib\n\n/-! We import LoopGT.Hidden -/\n'),
            ('a name that is not plain outside the header',
             'module\n\nimport Mathlib\n\n/-! We import Mathlib. -/\n'),
            ('another library in another form',
             'module\n\nimport Mathlib.«Order»\n'),
            ('a comment that does not end',
             'module\n\nimport Mathlib\n/-/-\nimport LoopGT.Hidden\n'),
        ):
            with self.subTest(name=name):
                found = lean_lint.refusals(text)
                self.assertEqual(len(found), 1, found)
                self.assertTrue(
                    found[0].startswith(('the file imports', 'the file has')),
                    found)
                self.assertEqual(lean_lint.findings(text)[:1], found)

    def test_plain_imports_pass(self):
        self.assertEqual(lean_lint.refusals(_GOOD), [])
        self.assertEqual(
            lean_lint.refusals('module\n\nimport/- a -/LoopGT.Core\n'
                               'public import LoopGT.Domains.Toy.Setup\n'), [])
        # Lean reads "/-/-/" as one whole comment, and so do the seals: the
        # import behind it is read, not hidden.
        self.assertEqual(
            lean_lint.findings('module\n\n/-/-/ public import/-/-/ '
                               'LoopGT.Lemmas.Bound\n'), [])


class CheckTest(git_fixture.GitTestCase):
    """The lint over the Lean files of a pull request."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            _PROOFS: 'theorem a : True := sorry\n',
            _OLD: 'axiom x : False\n'
        })
        patcher = mock.patch.object(maintainers,
                                    'load',
                                    return_value=frozenset({'owner'}))
        patcher.start()
        self.addCleanup(patcher.stop)

    def _main(self, branch: str, author: str = 'owner') -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = lean_lint.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD',
                '--branch', branch, '--author', author
            ])
        return code, output.getvalue()

    def test_only_changed_lean_files_are_read(self):
        self.commit({
            _CLAIM: _GOOD.replace('by omega\n\nend', 'by native_decide\n\nend'),
            'notes.md': 'axiom\n',
            _OLD: None,
        })
        found = lean_lint.check(self.root, self.base, 'HEAD')
        self.assertEqual(list(found), [_CLAIM])
        self.assertEqual(found[_CLAIM], ['line 24: "native_decide"'])

    def test_a_finding_fails_only_under_the_strict_rules(self):
        self.commit({_CLAIM: 'module\n#eval 1\n'})
        for branch, author, expected in (('agent/x', 'owner', 1),
                                         ('work', 'someone', 1), ('work',
                                                                  'owner', 0)):
            with self.subTest(branch=branch, author=author):
                code, output = self._main(branch, author)
                self.assertEqual(code, expected, output)
                self.assertIn(_CLAIM, output)
                self.assertEqual('FAIL' in output, bool(expected))

    def test_a_clean_pull_request_passes(self):
        self.commit({_CLAIM: _GOOD})
        code, output = self._main('agent/x')
        self.assertEqual(code, 0, output)
        self.assertIn('No Lean file holds', output)


_CALIBRATION_PROOF = ('lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
                      'Calibration/Proof.lean')
_CALIBRATION = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean'
_CERTIFICATE = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Certificate.lean'
_CHALLENGE = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'


class CalibrationTest(unittest.TestCase):
    """The files of a challenge's calibration and certificate module fail
    every part of every pull request whatever its rules."""

    def _report(self, kind: str, path: str, strict: bool = False) -> str:
        segment = stages.Segment(
            'base', 'head',
            maintainers.Rules(strict, 'the owner', 'paper/x', 'owner'), kind)
        # pylint: disable-next=protected-access
        return lean_lint._calibration_files({path: ['line 1: "sorryAx"']},
                                            segment)

    def test_a_calibration_under_the_owners_rules_fails_everywhere(self):
        # Every part that its report does not fail already: the owner's own
        # stage and a pull request that is not staged.
        for kind in (*stages.AGENT_KINDS, stages.MANUAL, stages.UNMARKED, ''):
            for path in (_CALIBRATION_PROOF, _CALIBRATION, _CERTIFICATE):
                with self.subTest(kind=kind, path=path):
                    report = self._report(kind, path)
                    self.assertIn('FAIL', report)
                    self.assertIn(path, report)

    def test_other_files_keep_their_rules(self):
        for path in (_CLAIM, 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.'
                     'lean', 'lean/LoopGT/Domains/Toy/Calibration.lean',
                     'lean/LoopGT/Domains/Toy/Certificate.lean',
                     'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
                     'Certificate/Lemma.lean'):
            for kind in (stages.MANUAL, ''):
                with self.subTest(path=path, kind=kind):
                    self.assertEqual(self._report(kind, path), '')

    def test_where_every_finding_fails_the_report_fails_on_it_already(self):
        self.assertEqual(
            self._report(stages.RESEARCH, _CALIBRATION_PROOF, True), '')
        for kind in stages.PIPELINE_KINDS:
            with self.subTest(kind=kind):
                self.assertEqual(self._report(kind, _CALIBRATION), '')


class StrictnessTest(unittest.TestCase):
    """Which parts of a pull request fail on every finding."""

    def _strict(self, kind: str, strict: bool, branch: str = 'paper/x') -> bool:
        return lean_lint.lints_strictly(
            stages.Segment('base', 'head',
                           maintainers.Rules(strict, 'reason', branch, 'owner'),
                           kind))

    def test_agents_wrote_the_lean_files_of_a_pipeline_s_stage(self):
        for kind in stages.PIPELINE_KINDS:
            with self.subTest(kind=kind):
                self.assertTrue(self._strict(kind, False))

    def test_the_owner_s_own_work_keeps_the_owner_s_rules(self):
        for kind in (stages.MANUAL, ''):
            for branch in ('paper/x', 'fix', 'sealed/x', 'x/seal/y'):
                with self.subTest(kind=kind, branch=branch):
                    self.assertFalse(self._strict(kind, False, branch))
                    self.assertTrue(self._strict(kind, True, branch))

    def test_agents_wrote_the_lean_files_of_a_seal_branch(self):
        # auto-setup and auto-challenge deliver the Modeler's files there.
        for branch in ('seal/worst-ratio-1201-0000', 'seal/toy-1201-0000'):
            with self.subTest(branch=branch):
                self.assertTrue(self._strict('', False, branch))

    def test_the_prefix_is_the_pipelines(self):
        self.assertEqual(lean_lint.SEAL_BRANCH_PREFIX, delivery.SEAL_PREFIX)


class CalibrationMainTest(git_fixture.GitTestCase):
    """The command line on a pull request that is not staged."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({'a.txt': 'a\n'})
        patcher = mock.patch.object(maintainers,
                                    'load',
                                    return_value=frozenset({'owner'}))
        patcher.start()
        self.addCleanup(patcher.stop)

    def _main(self, branch: str = 'fix') -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = lean_lint.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD',
                '--branch', branch, '--author', 'owner'
            ])
        return code, output.getvalue()

    def test_the_owners_own_calibration_is_linted_strictly(self):
        self.commit({_CALIBRATION: '#eval 1\n'})
        code, output = self._main()
        self.assertEqual(code, 1, output)
        self.assertIn('FAIL: agents wrote these files of a calibration', output)

    def test_the_owners_own_certificate_module_is_linted_strictly(self):
        self.commit({
            _CERTIFICATE: 'module\n\ndef check : Bool := by\n'
                          '  native_decide\n'
        })
        code, output = self._main()
        self.assertEqual(code, 1, output)
        self.assertIn('a calibration or a certificate module', output)

    def test_the_owners_other_files_are_only_reported(self):
        self.commit({_PROOFS: '#eval 1\n'})
        code, output = self._main()
        self.assertEqual(code, 0, output)
        self.assertIn('Reported, never a failure', output)

    def test_a_seal_branch_of_the_owner_is_linted_strictly(self):
        # The pull request of auto-challenge: the Modeler's challenge runs
        # code that reads a file that no seal pins.
        self.commit({
            _CHALLENGE: ('module\n\nrun_cmd do\n'
                         '  let text <- IO.FS.readFile "README.md"\n'
                         '  pure ()\n')
        })
        code, output = self._main('seal/worst-ratio-1201-0000')
        self.assertEqual(code, 1, output)
        self.assertIn(
            'A pipeline delivered this pull request on a branch that starts '
            'with "seal/" and agents wrote its Lean files, so they are '
            'linted under the strict rules.', output)
        self.assertIn(
            'FAIL: these Lean files hold what the strict rules '
            'forbid', output)
        # Elsewhere the owner's file is reported only.
        code, output = self._main('fix')
        self.assertEqual(code, 0, output)
        self.assertIn('Reported, never a failure', output)

    def test_a_file_reader_fails_the_owners_pull_request_too(self):
        for text in ('def Stmt_x : Prop := include_str "x" = ""\n',
                     'module\n\nimport LoopGT.«Toy.Setup»\n'):
            with self.subTest(text=text):
                self.commit({_PROOFS: text})
                code, output = self._main()
                self.assertEqual(code, 1, output)
                self.assertIn(
                    'FAIL: these Lean files rest on bytes that no seal pins',
                    output)
                self.assertIn(_PROOFS, output)


class PipelineStageTest(stage_fixture.BranchTestCase):
    """In the pull request of a paper, the Lean files of a stage that a
    pipeline committed are linted under the strict rules: agents wrote
    them, and code that runs there could read a file that no seal pins."""

    _CHALLENGE = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
    _SETUP = 'lean/LoopGT/Domains/Toy/Setup.lean'
    # A command that runs code, which reads a file while it elaborates.
    _READER = ('module\n\nrun_cmd do\n  let text ← IO.FS.readFile "README.md"'
               '\n  pure ()\n')

    def setUp(self):
        super().setUp()
        patcher = mock.patch.object(maintainers,
                                    'load',
                                    return_value=stage_fixture.OWNERS)
        patcher.start()
        self.addCleanup(patcher.stop)

    def _main(self) -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = lean_lint.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD',
                '--branch', stage_fixture.BRANCH, '--author', 'owner'
            ])
        return code, output.getvalue()

    def test_code_that_runs_in_a_pipeline_s_stage_fails(self):
        for line, path, text in (
            ('challenge toy@worst_ratio', self._CHALLENGE, self._READER),
            ('setup toy', self._SETUP, '#eval IO.FS.readFile "README.md"\n'),
        ):
            with self.subTest(line=line):
                self.git('reset', '-q', '--hard', self.base)
                self.stage(line, {path: text})
                code, output = self._main()
                self.assertEqual(code, 1, output)
                self.assertIn(
                    'A pipeline committed this stage and agents wrote its '
                    'Lean files, so they are linted under the strict rules.',
                    output)
                self.assertIn(
                    'FAIL: these Lean files hold what the strict '
                    'rules forbid', output)
                self.assertIn(path, output)

    def test_the_owner_s_own_stage_is_only_reported(self):
        self.stage(stages.MANUAL, {self._SETUP: self._READER})
        code, output = self._main()
        self.assertEqual(code, 0, output)
        self.assertIn('Reported, never a failure', output)

    def test_a_clean_stage_passes(self):
        self.stage('challenge toy@worst_ratio',
                   {self._CHALLENGE: 'module\n\npublic import Mathlib\n'})
        code, output = self._main()
        self.assertEqual(code, 0, output)
        self.assertIn('No Lean file holds', output)


if __name__ == '__main__':
    unittest.main()
