"""Tests for ci.gate.lean_lint: what a strict pull request may write in Lean."""

import contextlib
import io
import unittest
from unittest import mock

from ci.gate import lean_lint
from ci.gate import maintainers
from ci.gate import stages
from tests import git_fixture
from tests import stage_fixture

_CLAIM = 'lean/LoopGT/Domains/Toy/Claims/BetterBound/Proof.lean'
_PROOFS = 'lean/LoopGT/Domains/Toy/Proofs.lean'
_OLD = 'lean/LoopGT/Domains/Toy/Old.lean'
_GOOD = '''\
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
@[simp, aesop safe (rule_sets := [Foo])]
theorem helper' (n : Nat) : n ≤ n + 1 := by
  set_option linter.unusedVariables false in
  omega

theorem betterBound : Stmt_betterBound := fun n _ => by omega

end LoopGT.Toy.BetterBound
'''


class FindingsTest(unittest.TestCase):
    """What the lint finds in one file."""

    def test_a_good_proof_passes(self):
        self.assertEqual(lean_lint.findings(_GOOD), [])

    def test_every_banned_word_is_found(self):
        for word in (*lean_lint.BANNED, 'register_simp_attr',
                     'declare_syntax_cat'):
            with self.subTest(word=word):
                found = lean_lint.findings(
                    f'theorem a : True := by\n  {word}\n')
                self.assertEqual(found, [f'line 2: "{word}"'])

    def test_a_name_that_contains_a_banned_word_passes(self):
        text = ('theorem axioms_ok : True := trivial\n'
                'theorem macro\' : True := trivial\n'
                'def elaborate := 1\ndef nativeLike := 2\n')
        self.assertEqual(lean_lint.findings(text), [])

    def test_a_banned_word_in_a_comment_is_found(self):
        found = lean_lint.findings('/- We use no axiom. -/\n')
        self.assertEqual(found, ['line 1: "axiom"'])

    def test_commands_that_start_with_a_hash_are_found(self):
        for command in ('#eval', '#print', '#check', '#exit', '#guard_msgs'):
            with self.subTest(command=command):
                found = lean_lint.findings(f'{command} foo\n')
                self.assertEqual(found, [f'line 1: the command "{command}"'])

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
        found = lean_lint.findings('set_option debug.skipKernelTC true in\n'
                                   'set_option maxRecDepth 2000 in\n'
                                   'set_option pp.all true in\n')
        self.assertEqual(found, ['line 1: the option "debug.skipKernelTC"'])

    def test_attributes_outside_the_list_are_found(self):
        for text in ('@[init] def a := 1\n',
                     '@[simp, aesop safe (rule_sets := [Foo]), init]\n',
                     'attribute [local simp, -ext, init] foo\n',
                     'attribute\n  [scoped init] foo\n'):
            with self.subTest(text=text):
                self.assertEqual(lean_lint.findings(text),
                                 ['line 1: the attribute "init"'])

    def test_sorry_passes(self):
        self.assertEqual(lean_lint.findings('theorem a : True := sorry\n'), [])


class RefusalsTest(unittest.TestCase):
    """What no Lean file holds, whoever writes it: what reads a file while
    it elaborates, and an import that the seals do not read."""

    def test_every_file_reader_is_refused(self):
        for word in lean_lint.FILE_READERS:
            with self.subTest(word=word):
                text = f'def x := by\n  {word} "proof.lrat"\n'
                expected = [
                    f'line 2: "{word}", which reads a file while it '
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
                text = f'set_option {option} true\n'
                self.assertEqual(lean_lint.findings(text), [
                    f'line 1: the option "{option}", which switches on a '
                    'linter that reads files'
                ])
        self.assertEqual(
            lean_lint.findings('set_option linter.minImportsX true\n'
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
        self.commit({_CLAIM: '#eval 1\n'})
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


class CalibrationTest(unittest.TestCase):
    """The files of a challenge's calibration fail every part of every pull
    request whatever its rules."""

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
            for path in (_CALIBRATION_PROOF, _CALIBRATION):
                with self.subTest(kind=kind, path=path):
                    report = self._report(kind, path)
                    self.assertIn('FAIL', report)
                    self.assertIn(path, report)

    def test_other_files_keep_their_rules(self):
        for path in (_CLAIM, 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.'
                     'lean', 'lean/LoopGT/Domains/Toy/Calibration.lean'):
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

    def _strict(self, kind: str, strict: bool) -> bool:
        return lean_lint.lints_strictly(
            stages.Segment(
                'base', 'head',
                maintainers.Rules(strict, 'reason', 'paper/x', 'owner'), kind))

    def test_agents_wrote_the_lean_files_of_a_pipeline_s_stage(self):
        for kind in stages.PIPELINE_KINDS:
            with self.subTest(kind=kind):
                self.assertTrue(self._strict(kind, False))

    def test_the_owner_s_own_work_keeps_the_owner_s_rules(self):
        for kind in (stages.MANUAL, ''):
            with self.subTest(kind=kind):
                self.assertFalse(self._strict(kind, False))
                self.assertTrue(self._strict(kind, True))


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

    def _main(self) -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = lean_lint.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD',
                '--branch', 'fix', '--author', 'owner'
            ])
        return code, output.getvalue()

    def test_the_owners_own_calibration_is_linted_strictly(self):
        self.commit({_CALIBRATION: '#eval 1\n'})
        code, output = self._main()
        self.assertEqual(code, 1, output)
        self.assertIn('FAIL: agents wrote these files of a calibration', output)

    def test_the_owners_other_files_are_only_reported(self):
        self.commit({_PROOFS: '#eval 1\n'})
        code, output = self._main()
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
            ('attest toy@worst_ratio', _CALIBRATION, self._READER),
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
