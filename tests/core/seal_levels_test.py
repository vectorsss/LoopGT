"""Tests for the level of a result over everything its statement imports."""

import contextlib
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
    """Reading the imports of a Lean file."""

    def test_header_with_comments_and_kinds_of_import(self):
        text = ('/- A file. -/\nmodule\n\n-- First the Core.\n'
                'public import LoopGT.Core\n'
                'import Mathlib.Data.Real.Basic Mathlib.Order.Basic\n'
                '/- Between\n   the imports. -/\n'
                '/- A note -- with dashes. -/\n'
                'meta import A.B -- a comment\n'
                'private import C\n'
                'public meta import D\n\n'
                '/-! Docs. import E -/\n'
                'import F\n')
        with _file(text) as path:
            self.assertEqual(seal.module_imports(path), [
                'LoopGT.Core', 'Mathlib.Data.Real.Basic', 'Mathlib.Order.Basic',
                'A.B', 'C', 'D'
            ])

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
        self.assertEqual(
            seal.statement_levels(self.root, 'toy', 'better_bound'), {
                'toy': seal.AGENT,
                'toy:better_bound': seal.AGENT,
                'toy:earlier_bound': seal.DRAFT,
            })
        self.assertEqual(self._level(), seal.DRAFT)
        self._seal('toy:earlier_bound')
        self.assertEqual(self._level(), seal.AGENT)

    def test_a_human_claim_on_an_agent_claim_is_agent(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.EarlierBound'))
        self._seal('toy:earlier_bound')
        self._freeze('domains/toy/domain.json', f'{_LEAN}/Setup.lean',
                     f'{_LEAN}/Statements.lean',
                     'domains/toy/claims/better_bound.json',
                     f'{_LEAN}/Claims/BetterBound.lean')
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.HUMAN)
        self.assertEqual(self._level(), seal.AGENT)

    def test_modules_of_no_unit_are_drafts_at_any_depth(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.EarlierBound'))
        self._write('Claims/EarlierBound.lean',
                    _statement(f'{_MODULE}.Setup', f'{_MODULE}.Lemmas.Helper'))
        self._write('Lemmas/Helper.lean', _statement(f'{_MODULE}.Setup'))
        self._seal('toy:earlier_bound')
        self._seal('toy:better_bound')
        found = seal.statement_levels(self.root, 'toy', 'better_bound')
        self.assertEqual(found[f'{_MODULE}.Lemmas.Helper'], seal.DRAFT)
        self.assertEqual(self._level(), seal.DRAFT)

    def test_a_missing_module_of_the_library_is_a_draft(self):
        self._write('Claims/BetterBound.lean',
                    _statement(f'{_MODULE}.Claims.Gone'))
        self._seal('toy:better_bound')
        self.assertEqual(
            seal.statement_levels(self.root, 'toy',
                                  'better_bound')[f'{_MODULE}.Claims.Gone'],
            seal.DRAFT)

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
        self._seal('toy:better_bound')
        printed = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}):
            with contextlib.redirect_stdout(printed):
                self.assertEqual(cli.main(['levels']), 0)
        self.assertIn(
            'toy:better_bound\tdraft\t(the claim itself: agent; draft: '
            'toy:earlier_bound)', printed.getvalue())
        self.assertIn('toy:earlier_bound\tdraft\n', printed.getvalue())
        result = self.root / 'results' / 'better_bound'
        result.mkdir(parents=True, exist_ok=True)
        (result / 'result.json').write_text(
            json.dumps(
                json.loads(fake_repo.result_record('APPROVE')) |
                {'status': 'verified'}))
        records, _ = ledger.load_all(self.root)
        self.assertIn('| draft |', ledger.render_table(self.root, records))
        self.assertIn('or an import is missing or still a draft',
                      ' '.join(ledger.validate(self.root, records[0])))


class SiteTest(website_fixture.SiteTestCase):
    """The site shows the level of the result, as levels and the ledger do."""

    def test_a_claim_on_a_draft_claim_shows_as_a_draft(self):
        statement = website_fixture.claim_files('better_bound')[1]
        text = (self.root / statement).read_text()
        self.commit({
            statement: 'module\n\npublic import LoopGT.Domains.Toy.'
                       'Claims.NewClaim\n\n' + text
        })
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.AGENT)
        self.assertEqual(seal.result_level(self.root, 'toy', 'better_bound'),
                         seal.DRAFT)
        page = build.files(self.corpus())['results/better_bound.html']
        self.assertIn('Statement is a draft', page)
        self.assertNotIn('Statement reviewed by an agent', page)


if __name__ == '__main__':
    unittest.main()
