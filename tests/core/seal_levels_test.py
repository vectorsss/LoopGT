"""Tests for the level of a result over everything its statement imports."""

import contextlib
import hashlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from loopgt import cli
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.records import ledger
from loopgt.records import scaffold
from loopgt.website import build
from tests import fake_repo
from tests import website_fixture

_LEAN = 'lean/LoopGT/Domains/Toy'
_MODULE = 'LoopGT.Domains.Toy'


@contextlib.contextmanager
def _file(text: str):
    """Yields a temporary Lean file with a text."""
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / 'File.lean'
        path.write_text(text)
        yield path


def _statement(*imports: str) -> str:
    """A statement file of a claim with its import commands."""
    lines = ['module', '', '-- What this claim builds on.']
    lines += [f'public import {module}' for module in imports]
    lines += [
        '', '/-! The claim. -/', '', '@[expose] public section', '',
        'def Stmt_claim : Prop := True', ''
    ]
    return '\n'.join(lines)


class ImportsTest(unittest.TestCase):
    """Reading the imports of a Lean file, as Lean reads its header."""

    def test_header_with_comments_and_kinds_of_import(self):
        text = ('/- A file. -/\nmodule\n\n-- First the Core.\n'
                'public import LoopGT.Core\n'
                'import Mathlib.Data.Real.Basic\n'
                '/- Between\n   the imports. /- Nested. -/ still -/\n'
                '/- A note -- with dashes. -/ import Mathlib.Order.Basic\n'
                'meta import A.B -- a comment\n'
                'private import C\n'
                'public meta import all D\n'
                'public\n  import E.F\n'
                'import/- glued -/G--glued\n\n'
                '/-! Docs. import H -/\n'
                'import I\n')
        with _file(text) as path:
            self.assertEqual(seal.module_imports(path), [
                'LoopGT.Core', 'Mathlib.Data.Real.Basic', 'Mathlib.Order.Basic',
                'A.B', 'C', 'D', 'E.F', 'G'
            ])

    def test_a_block_comment_before_an_import_on_one_line(self):
        text = ('module\n\n/- What it builds on. -/ public import '
                f'{_MODULE}.Challenges.WorstRatio\n')
        with _file(text) as path:
            self.assertEqual(seal.module_imports(path),
                             [f'{_MODULE}.Challenges.WorstRatio'])

    def test_prelude(self):
        for text in (f'prelude\nimport Init.Prelude\nimport {_MODULE}.Setup\n',
                     f'module\nprelude\npublic import {_MODULE}.Setup\n'):
            with self.subTest(text=text):
                with _file(text) as path:
                    self.assertEqual(
                        seal.module_imports(path)[-1], f'{_MODULE}.Setup')

    def test_an_import_of_the_library_outside_the_header_is_refused(self):
        for text in (
                f'module\n\n/-! Docs. -/\n\npublic import {_MODULE}.Setup\n',
                f'module\ndef x := 1\nimport {_MODULE}.Setup\n',
                f'module\n/- import {_MODULE}.Setup -/\n'):
            with self.subTest(text=text):
                with _file(text) as path:
                    with self.assertRaisesRegex(seal.ImportsUnreadable,
                                                'outside its header'):
                        seal.module_imports(path)
        # Where Lean stops reading the header, the reader stops trusting it.
        with _file(f'/- unclosed\nimport {_MODULE}.Setup\n') as path:
            with self.assertRaisesRegex(seal.ImportsUnreadable,
                                        'comment that does not end'):
                seal.module_imports(path)
        with _file('module\n/-! It needs no import of Mathlib. -/\n') as path:
            self.assertEqual(seal.module_imports(path), [])

    def test_a_name_that_is_not_plain_is_unreadable(self):
        # Lean reads each of them, some as another file than their plain
        # reading: LoopGT/Domains/Toy.Setup.lean, .../Toy/Setup℘.lean.
        for name in (f'{_MODULE}.Claims.BetterBound.™',
                     f'{_MODULE}.Claims.«a\nb»', 'LoopGT.Domains.«Toy.Setup»',
                     f'{_MODULE}.Setup℘', f'{_MODULE}.Setα',
                     '«LoopGT».Domains.Toy.Setup', f'{_MODULE}.Setup!',
                     f'{_MODULE}.Setup.', 'Mathlib.Order℘', 'all'):
            with self.subTest(name=name):
                with _file(f'module\n\npublic import {name}\n') as path:
                    with self.assertRaisesRegex(seal.ImportsUnreadable,
                                                'not a plain module name'):
                        seal.module_imports(path)

    def test_an_import_glued_to_a_comment_is_read_as_lean_reads_it(self):
        glued = f'public import/- -/{_MODULE}.Challenges.WorstRatio\n'
        with _file(f'module\n\n{glued}') as path:
            self.assertEqual(seal.module_imports(path),
                             [f'{_MODULE}.Challenges.WorstRatio'])
        # After a name the reader cannot read, it reads nothing more.
        with _file(f'module\n\npublic import {_MODULE}.Claims.BetterBound.'
                   f'™\n{glued}') as path:
            with self.assertRaisesRegex(seal.ImportsUnreadable,
                                        'not a plain module name'):
                seal.module_imports(path)
        # Outside the header, the scan finds it all the same.
        for text in (f'module\n\n/-! Docs. -/\n{glued}',
                     f'module\n\nimport Mathlib\n-- {glued}'):
            with self.subTest(text=text):
                with _file(text) as path:
                    with self.assertRaisesRegex(seal.ImportsUnreadable,
                                                'outside its header'):
                        seal.module_imports(path)

    def test_a_name_that_is_not_plain_is_refused_anywhere(self):
        # Of the library or not: where the reader cannot read what follows
        # "import", it cannot tell what Lean would read there.
        for name in ('LoopGT.Domains.«Toy.Setup»', '«LoopGT.Domains»',
                     f'{_MODULE}.Setup℘', 'Mathlib.℘,', 'Mathlib.'):
            with self.subTest(name=name):
                with _file(f'module\n\nimport Mathlib\n\n/-! We import {name} '
                           'nowhere. -/\n') as path:
                    with self.assertRaisesRegex(seal.ImportsUnreadable,
                                                'not a plain module name'):
                        seal.module_imports(path)
        # A plain name that is no module of the library is no concern.
        with _file('module\n\nimport Mathlib\n\n/-! We import Mathlib as '
                   'it is. -/\n') as path:
            self.assertEqual(seal.module_imports(path), ['Mathlib'])

    def test_a_file_that_is_not_utf_8_is_unreadable(self):
        with _file('') as path:
            path.write_bytes(b'module\n\xff\n')
            with self.assertRaises(seal.ImportsUnreadable):
                seal.module_imports(path)

    def test_missing_file_imports_nothing(self):
        with _file('') as path:
            missing = path.with_name('gone.lean')
            self.assertEqual(seal.module_imports(missing), [])

    def test_camel_case_is_the_scaffold_s(self):
        for name in ('toy', 'better_bound', 'a_b_c', 'pollution_shapley'):
            self.assertEqual(seal.camel_case(name), scaffold.camel_case(name))
        self.assertNotIn('scaffold', seal.__dict__)


class ResultLevelTest(fake_repo.TestCase):
    """A result takes the lowest level of everything its statement imports."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_claim(self.root, claim='better_bound')
        fake_repo.write_claim(self.root, claim='earlier_bound')
        self._write('Claims/EarlierBound.lean', _statement(f'{_MODULE}.Setup'))

    def _write(self, name: str, text: str) -> None:
        path = self.root / _LEAN / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def _seal(self, unit: str) -> None:
        seal.seal(self.root,
                  unit,
                  fake_repo.review(self.root, unit).run_id,
                  runner=fake_repo.lean_ok)

    def _freeze(self, *names: str) -> None:
        with (self.root / 'FROZEN').open('a') as frozen:
            frozen.write(''.join(f'{name}\n' for name in names))
        freeze.lock(self.root)

    def _level(self) -> str:
        return seal.result_level(self.root, 'toy', 'better_bound')

    def test_an_imported_draft_claim_lowers_the_level(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.EarlierBound'))
        self._seal('toy:better_bound')
        # It rests on a draft, so it is stale until that draft is sealed.
        self.assertEqual(
            seal.statement_levels(self.root, 'toy', 'better_bound'), {
                'toy': seal.AGENT,
                'toy:better_bound': seal.DRAFT,
                'toy:earlier_bound': seal.DRAFT,
            })
        self.assertEqual(
            seal.stale(self.root, 'toy:better_bound'),
            ['toy:earlier_bound, which it imports, is not sealed or frozen'])
        self.assertEqual(self._level(), seal.DRAFT)
        self._seal('toy:earlier_bound')
        self.assertEqual(self._level(), seal.AGENT)
        self.assertEqual(seal.result_stale(self.root, 'toy', 'better_bound'),
                         [])

    def test_a_frozen_claim_is_human_only_on_frozen_imports(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.EarlierBound'))
        self._seal('toy:earlier_bound')
        self._freeze('domains/toy/domain.json', f'{_LEAN}/Setup.lean',
                     f'{_LEAN}/Statements.lean',
                     'domains/toy/claims/better_bound.json',
                     f'{_LEAN}/Claims/BetterBound.lean')
        self.assertEqual(seal.level(self.root, 'toy'), seal.HUMAN)
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.DRAFT)
        self.assertEqual(self._level(), seal.DRAFT)
        self._freeze('domains/toy/claims/earlier_bound.json',
                     f'{_LEAN}/Claims/EarlierBound.lean')
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.HUMAN)
        self.assertEqual(self._level(), seal.HUMAN)

    def test_modules_of_no_unit_are_drafts_at_any_depth(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.EarlierBound'))
        self._write('Claims/EarlierBound.lean',
                    _statement(f'{_MODULE}.Setup', f'{_MODULE}.Lemmas.Helper'))
        self._write('Lemmas/Helper.lean', _statement(f'{_MODULE}.Setup'))
        # A seal refuses them; one made by hand rests on them, and is stale.
        with self.assertRaisesRegex(
                run_record.RunRefusedError,
                'Lemmas/Helper.lean, which belongs to no '
                'unit'):
            fake_repo.review(self.root, 'toy:earlier_bound')
        fake_repo.hand_seal(self.root, 'toy:earlier_bound')
        fake_repo.hand_seal(self.root, 'toy:better_bound')
        found = seal.statement_levels(self.root, 'toy', 'better_bound')
        self.assertEqual(found[f'{_MODULE}.Lemmas.Helper'], seal.DRAFT)
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.AGENT)
        self.assertIn('Lemmas/Helper.lean, which belongs to no unit',
                      ' '.join(seal.stale(self.root, 'toy:better_bound')))
        self.assertEqual(self._level(), seal.DRAFT)

    def test_a_missing_module_of_the_library_is_a_draft(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.Gone'))
        fake_repo.hand_seal(self.root, 'toy:better_bound')
        self.assertEqual(
            seal.statement_levels(self.root, 'toy',
                                  'better_bound')[f'{_MODULE}.Claims.Gone'],
            seal.DRAFT)

    def test_a_statement_with_a_hidden_import_is_a_draft(self):
        self._write(
            'Claims/BetterBound.lean',
            'module\n\n/-! The claim. -/\n\npublic import '
            f'{_MODULE}.Claims.EarlierBound\n')
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'outside its header'):
            fake_repo.review(self.root, 'toy:better_bound')
        fake_repo.hand_seal(self.root, 'toy:better_bound')
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.AGENT)
        self.assertEqual(
            seal.statement_levels(self.root, 'toy',
                                  'better_bound')['toy:better_bound'],
            seal.DRAFT)

    def test_an_import_after_a_block_comment_counts(self):
        self._seal('toy:earlier_bound')
        self._write(
            'Claims/BetterBound.lean', 'module\n\n/- It builds on this. -/ '
            f'public import {_MODULE}.Claims.EarlierBound\n')
        self._seal('toy:better_bound')
        self.assertIn('toy:earlier_bound',
                      seal.statement_levels(self.root, 'toy', 'better_bound'))
        self.assertIn(
            f'{_LEAN}/Claims/EarlierBound.lean',
            freeze.read_seals(self.root)['toy:better_bound']['imports'])

    def test_the_core_and_mathlib_do_not_lower_it(self):
        self._write(
            'Claims/BetterBound.lean',
            _statement('Mathlib', 'LoopGT.Core', f'{_MODULE}.Setup',
                       f'{_MODULE}.Statements'))
        self._seal('toy:better_bound')
        self.assertEqual(
            seal.statement_levels(self.root, 'toy', 'better_bound'), {
                'toy': seal.AGENT,
                'toy:better_bound': seal.AGENT
            })
        self.assertEqual(self._level(), seal.AGENT)

    def test_a_cycle_ends(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.EarlierBound'))
        self._write('Claims/EarlierBound.lean',
                    _statement(f'{_MODULE}.Claims.BetterBound'))
        self.assertEqual(self._level(), seal.DRAFT)

    def test_levels_the_ledger_and_the_index_agree(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.EarlierBound'))
        # A seal by hand of a claim that imports a draft, which is stale.
        fake_repo.hand_seal(self.root, 'toy:better_bound')
        printed = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}):
            with contextlib.redirect_stdout(printed):
                self.assertEqual(cli.main(['levels']), 0)
        self.assertIn(
            'toy:better_bound\tdraft\t(stale: toy:better_bound: '
            'toy:earlier_bound, which it imports, is not sealed or frozen)',
            printed.getvalue())
        self.assertIn('toy:earlier_bound\tdraft\n', printed.getvalue())
        result = self.root / 'results' / 'better_bound'
        result.mkdir(parents=True, exist_ok=True)
        (result / 'result.json').write_text(
            json.dumps(
                json.loads(fake_repo.result_record('APPROVE')) |
                {'status': 'verified'}))
        records, _ = ledger.load_all(self.root)
        self.assertIn(
            '| stale: toy:better\\_bound: toy:earlier\\_bound, which it '
            'imports, is not sealed or frozen |',
            ledger.render_table(self.root, records))
        self.assertIn('rests on a specification that is stale',
                      ' '.join(ledger.validate(self.root, records[0])))


class StaleTest(fake_repo.TestCase):
    """A sealed claim rests on the bytes it was sealed on."""

    _CHALLENGE = 'toy@worst_ratio'
    _QUESTION_LEAN = f'{_LEAN}/Challenges/WorstRatio.lean'

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_challenge(self.root)
        self._seal(self._CHALLENGE)
        for claim in ('first_claim', 'second_claim'):
            fake_repo.write_claim(self.root, claim=claim)
            camel = ''.join(part.capitalize() for part in claim.split('_'))
            (self.root / _LEAN / 'Claims' / f'{camel}.lean').write_text(
                _statement(f'{_MODULE}.Challenges.WorstRatio'))
            self._seal(f'toy:{claim}')

    def _seal(self, unit: str) -> dict:
        return seal.seal(self.root,
                         unit,
                         fake_repo.review(self.root, unit).run_id,
                         runner=fake_repo.lean_from_proved_file)

    def _levels(self) -> list[str]:
        return [
            seal.result_level(self.root, 'toy', claim)
            for claim in ('first_claim', 'second_claim')
        ]

    def _change_challenge(self, text: str) -> None:
        self.assertEqual(seal.unseal(self.root, self._CHALLENGE),
                         ['toy:first_claim', 'toy:second_claim'])
        (self.root / self._QUESTION_LEAN).write_text(text)
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            self._seal(self._CHALLENGE)

    def test_a_seal_records_what_it_imports(self):
        entry = freeze.read_seals(self.root)['toy:first_claim']
        self.assertEqual(entry['imports'], {
            self._QUESTION_LEAN: freeze.digest(self.root / self._QUESTION_LEAN)
        })
        self.assertEqual(seal.stale(self.root, 'toy:first_claim'), [])
        self.assertEqual(self._levels(), [seal.AGENT, seal.AGENT])

    def test_a_changed_import_makes_it_stale(self):
        self._change_challenge('def lower (c : Rat) : Prop := False\n')
        self.assertEqual(seal.level(self.root, self._CHALLENGE), seal.AGENT)
        self.assertEqual(seal.level(self.root, 'toy:first_claim'), seal.AGENT)
        self.assertEqual(seal.stale(self.root, 'toy:first_claim'), [
            f'{self._QUESTION_LEAN}, which it imports, changed after its seal'
        ])
        self.assertEqual(self._levels(), [seal.DRAFT, seal.DRAFT])
        self.assertEqual(seal.result_stale(self.root, 'toy', 'first_claim'), [
            f'toy:first_claim: {self._QUESTION_LEAN}, which it imports, '
            'changed after its seal'
        ])

    def test_a_new_import_makes_it_stale(self):
        self._change_challenge(_statement(f'{_MODULE}.Statements'))
        self.assertIn(
            f'it imports {_LEAN}/Statements.lean, which its seal does not '
            'record', seal.stale(self.root, 'toy:first_claim'))
        self.assertEqual(self._levels(), [seal.DRAFT, seal.DRAFT])

    def test_an_unsealed_import_makes_it_stale_until_it_is_sealed_again(self):
        self.assertEqual(seal.unseal(self.root, self._CHALLENGE),
                         ['toy:first_claim', 'toy:second_claim'])
        self.assertEqual(
            seal.stale(self.root, 'toy:first_claim'),
            ['toy@worst_ratio, which it imports, is not sealed or frozen'])
        self.assertEqual(self._levels(), [seal.DRAFT, seal.DRAFT])
        # The same bytes, sealed again: nothing the claims rest on changed.
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            self._seal(self._CHALLENGE)
        self.assertEqual(seal.stale(self.root, 'toy:first_claim'), [])
        self.assertEqual(self._levels(), [seal.AGENT, seal.AGENT])
        self.assertIsNone(seal.uncalibrated(self.root, self._CHALLENGE))

    def test_a_seal_refuses_imports_that_changed_after_the_review(self):
        fake_repo.write_claim(self.root, claim='third_claim')
        (self.root / _LEAN / 'Claims' / 'ThirdClaim.lean').write_text(
            _statement(f'{_MODULE}.Claims.Draft'))
        fake_repo.write_claim(self.root, claim='draft')
        record = fake_repo.review(self.root, 'toy:third_claim')
        self.assertEqual(list(record.reviewed_imports),
                         [f'{_LEAN}/Claims/Draft.lean'])
        (self.root / _LEAN / 'Claims' /
         'Draft.lean').write_text('def Stmt_claim : Prop := False\n')
        with self.assertRaisesRegex(seal.SealError,
                                    'the files it imports changed since'):
            seal.seal(self.root,
                      'toy:third_claim',
                      record.run_id,
                      runner=fake_repo.lean_ok)

    def test_a_seal_refuses_an_import_of_a_calibration(self):
        fake_repo.write_claim(self.root, claim='third_claim')
        (self.root / _LEAN / 'Claims' / 'ThirdClaim.lean').write_text(
            _statement(f'{_MODULE}.Challenges.WorstRatio.Calibration'))
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'evidence, not content'):
            fake_repo.review(self.root, 'toy:third_claim')

    def test_a_seal_without_imports_does_not_read(self):
        lock = freeze.read_lock(self.root)
        del lock.units['toy:first_claim']['imports']
        freeze.write_lock(self.root, lock)
        self.assertIn('the "imports" of toy:first_claim are not',
                      ' '.join(seal.stale(self.root, 'toy:first_claim')))
        with self.assertRaisesRegex(seal.SealError, 'unreadable'):
            seal.unseal(self.root, self._CHALLENGE)


class UnreadableImportTest(fake_repo.TestCase):
    """A statement or a calibration that names a module in a form that the
    core does not read as Lean does is refused: never sealed on a guess."""

    # Each is a module that Lean reads, some as another file than their
    # plain reading: Toy.Setup.lean, Toy/Setup℘.lean, BetterBound/™.lean.
    _FORMS = (f'{_MODULE}.Claims.BetterBound.™', f'{_MODULE}.Claims.«a\nb»',
              'LoopGT.Domains.«Toy.Setup»', f'{_MODULE}.Setup℘',
              f'{_MODULE}.Claims.BetterBound.™\npublic import/- -/'
              f'{_MODULE}.Challenges.WorstRatio')
    _CHALLENGE = 'toy@worst_ratio'
    _CLAIM = 'toy:better_bound'

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        self._seal(self._CHALLENGE, skip_build=True)
        fake_repo.calibrate(self.root, kind='bound')
        fake_repo.write_claim(self.root)

    def _seal(self, unit: str, **kwargs) -> dict:
        return seal.seal(self.root,
                         unit,
                         fake_repo.review(self.root, unit).run_id,
                         runner=fake_repo.lean_ok,
                         **kwargs)

    def test_in_a_statement(self):
        statement = self.root / _LEAN / 'Claims/BetterBound.lean'
        unit = seal.parse_unit(self._CLAIM)
        for form in self._FORMS:
            with self.subTest(form=form):
                statement.write_text(f'module\n\npublic import {form}\n\n'
                                     'def Stmt_claim : Prop := True\n')
                with self.assertRaisesRegex(seal.ImportsUnreadable,
                                            'not a plain module name'):
                    seal.imports(self.root, unit)
                with self.assertRaisesRegex(run_record.RunRefusedError,
                                            'not a plain module name'):
                    fake_repo.review(self.root, self._CLAIM)
                # A seal that did not read it does not make it count.
                fake_repo.hand_seal(self.root, self._CLAIM)
                self.assertEqual(
                    seal.statement_levels(self.root, 'toy',
                                          'better_bound')[self._CLAIM],
                    seal.DRAFT)
                seal.unseal(self.root, self._CLAIM)

    def test_in_a_calibration(self):
        statements = (self.root / _LEAN /
                      'Challenges/WorstRatio/Calibration.lean')
        text = statements.read_text()
        unit = seal.parse_unit(self._CHALLENGE)
        for form in self._FORMS:
            with self.subTest(form=form):
                statements.write_text(f'module\n\npublic import {form}\n\n'
                                      f'{text}')
                with self.assertRaisesRegex(seal.ImportsUnreadable,
                                            'not a plain module name'):
                    seal.material_imports(self.root, unit)
                for kind in ('calibration', 'content'):
                    with self.assertRaisesRegex(run_record.RunRefusedError,
                                                'not a plain module name'):
                        fake_repo.review(self.root,
                                         self._CHALLENGE,
                                         review_kind=kind)

    def test_an_import_glued_to_a_comment_is_pinned(self):
        # A draft challenge, imported as `import/- -/<module>`.
        seal.unseal(self.root, self._CHALLENGE)
        challenge_lean = f'{_LEAN}/Challenges/WorstRatio.lean'
        (self.root / _LEAN / 'Claims/BetterBound.lean').write_text(
            f'module\n\npublic import/- -/{_MODULE}.Challenges.WorstRatio\n\n'
            'def Stmt_claim : Prop := True\n')
        entry = self._seal(self._CLAIM)
        self.assertEqual(list(entry['imports']), [challenge_lean])
        self.assertEqual(
            seal.statement_levels(self.root, 'toy',
                                  'better_bound')[self._CHALLENGE], seal.DRAFT)
        self.assertEqual(seal.result_level(self.root, 'toy', 'better_bound'),
                         seal.DRAFT)
        (self.root / challenge_lean).write_text('def lower (c : Rat) : '
                                                'Prop := False\n')
        self.assertIn(
            f'{challenge_lean}, which it imports, changed after its '
            'seal', seal.stale(self.root, self._CLAIM))

    def test_an_import_glued_to_a_comment_in_a_calibration_is_pinned(self):
        statements = (self.root / _LEAN /
                      'Challenges/WorstRatio/Calibration.lean')
        statements.write_text(f'module\n\npublic import/- -/{_MODULE}.'
                              f'Statements\n\n{statements.read_text()}')
        self.assertEqual(
            seal.material_imports(self.root, seal.parse_unit(self._CHALLENGE)),
            {
                f'{_LEAN}/Statements.lean':
                    freeze.digest(self.root / _LEAN / 'Statements.lean')
            })


class WholeCommentTest(fake_repo.TestCase):
    """``/-/-/`` is one whole comment for Lean and Lake: the character after
    ``/-`` is part of no ``-/``. An import behind it is read, and a module of
    no unit behind it is refused as any other."""

    # Before an import, between import and its module, and both.
    _HEADERS = ('/-/-/ public import LoopGT.Lemmas.Bound',
                'public import/-/-/ LoopGT.Lemmas.Bound',
                '/-/-/ public import/-/-/ LoopGT.Lemmas.Bound')
    _CHALLENGE = 'toy@worst_ratio'
    _CLAIM = 'toy:better_bound'

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_challenge(self.root)
        fake_repo.write_claim(self.root)
        # A module of no unit, such as a shared lemma.
        lemma = self.root / 'lean/LoopGT/Lemmas/Bound.lean'
        lemma.parent.mkdir(parents=True)
        lemma.write_text('def bound : Nat := 2\n')

    def test_in_a_statement(self):
        statement = self.root / _LEAN / 'Claims/BetterBound.lean'
        unit = seal.parse_unit(self._CLAIM)
        for header in self._HEADERS:
            with self.subTest(header=header):
                statement.write_text(f'module\n\n{header}\n\n'
                                     'def Stmt_claim : Prop := True\n')
                self.assertEqual(seal.module_imports(statement),
                                 ['LoopGT.Lemmas.Bound'])
                with self.assertRaisesRegex(seal.SealError,
                                            'belongs to no unit'):
                    seal.imports(self.root, unit)
                with self.assertRaisesRegex(run_record.RunRefusedError,
                                            'belongs to no unit'):
                    fake_repo.review(self.root, self._CLAIM)
                self.assertEqual(
                    seal.statement_levels(
                        self.root, 'toy',
                        'better_bound')['LoopGT.Lemmas.Bound'], seal.DRAFT)

    def test_in_a_calibration(self):
        statements = (self.root / _LEAN /
                      'Challenges/WorstRatio/Calibration.lean')
        text = statements.read_text()
        unit = seal.parse_unit(self._CHALLENGE)
        for header in self._HEADERS:
            with self.subTest(header=header):
                statements.write_text(f'module\n\n{header}\n\n{text}')
                with self.assertRaisesRegex(seal.SealError,
                                            'belongs to no unit'):
                    seal.material_imports(self.root, unit)
                with self.assertRaisesRegex(run_record.RunRefusedError,
                                            'belongs to no unit'):
                    fake_repo.review(self.root, self._CHALLENGE)


class CarriageReturnTest(WholeCommentTest):
    """A carriage return that stands alone stays in a line comment, which
    Lean and Lake run to the next line break: the import behind that is
    read, and a module of no unit there is refused as any other. Read as a
    text file of Python, the comment would end at the carriage return, and
    the seals would pin the sealed Setup instead."""

    _HEADERS = ('public import -- the bound \r LoopGT.Domains.Toy.Setup\n'
                'LoopGT.Lemmas.Bound',
                'import all -- the bound \r LoopGT.Domains.Toy.Setup\n'
                '  LoopGT.Lemmas.Bound')


class SiteTest(website_fixture.SiteTestCase):
    """The site shows the level of the result, as levels and the ledger do."""

    def test_a_claim_on_a_draft_claim_shows_as_a_draft(self):
        statement = website_fixture.claim_files('better_bound')[1]
        text = ('module\n\npublic import LoopGT.Domains.Toy.Claims.NewClaim\n'
                '\n' + (self.root / statement).read_text())
        lock = json.loads((self.root / 'sealed.lock').read_text())
        lock['units']['toy:better_bound']['files'][statement] = (hashlib.sha256(
            text.encode('utf-8')).hexdigest())
        self.commit({statement: text, 'sealed.lock': json.dumps(lock)})
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.AGENT)
        self.assertEqual(seal.result_level(self.root, 'toy', 'better_bound'),
                         seal.DRAFT)
        page = build.files(self.corpus())['results/better_bound.html']
        self.assertIn('Statement is a draft', page)
        self.assertNotIn('Statement reviewed by an agent', page)


if __name__ == '__main__':
    unittest.main()
