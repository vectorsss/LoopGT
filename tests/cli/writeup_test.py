"""Tests for loopgt.cli: the commands ``auto-writeup`` and
``build-writeup``."""

import contextlib
import io
import json
import os
import unittest
from unittest import mock

from loopgt import cli
from loopgt.pipelines import delivery
from loopgt.pipelines import writeup
from loopgt.pipelines import writeup_build
from loopgt.records import writeups
from tests import fake_repo
from tests.pipelines import writeup_build_test
from tests.records import writeups_test

NAME = writeups_test.NAME
RESULT = writeups_test.RESULT


class _Commands(fake_repo.TestCase):
    """A repository with one result that a paper may cover."""

    def setUp(self):
        super().setUp()
        writeups_test.make_repo(self.root)

    def main(self, *argv: str) -> tuple[int, str, str]:
        """Runs the command line in the test's repository."""
        output, errors = io.StringIO(), io.StringIO()
        with mock.patch.dict(os.environ, {
                'LOOPGT_ROOT': str(self.root),
                **fake_repo.ENVIRON
        }), contextlib.redirect_stdout(output), \
                contextlib.redirect_stderr(errors):
            os.environ.pop('LOOPGT_PROFILE', None)
            code = cli.main(list(argv))
        return code, output.getvalue(), errors.getvalue()


class AutoWriteupTest(_Commands):
    """``auto-writeup``."""

    def outcome(self, **fields) -> writeup.WriteupOutcome:
        """An outcome of the pipeline, delivered unless a field says no."""
        given = {
            'name': NAME,
            'title': writeups_test.TITLE,
            'results': (RESULT,),
            'branch': 'writeup/toy_bound',
            'commit': 'c' * 40,
            'steps': (),
            'drafts': ({
                'run_id': 'run-2'
            },),
            'reviews': ({
                'run_id': 'run-3'
            },),
            'delivered': {
                'sha256': 'ab' * 32,
                'pull_request': ''
            },
            'used': 1500000.0,
            'ended': 'the paper is delivered',
            **fields
        }
        return writeup.WriteupOutcome(**given)

    def start(self, *flags: str, outcome=None):
        """Runs the command with the pipeline replaced by a stand-in."""
        with mock.patch.object(writeup,
                               'auto_writeup',
                               return_value=outcome or
                               self.outcome()) as started:
            found = self.main('auto-writeup', 'toy', NAME, *flags)
        return found, started

    def test_the_flags_reach_the_pipeline(self):
        (code, output,
         errors), started = self.start('--results', RESULT, '--title',
                                       'A title', '--drafts', '2', '--budget',
                                       '5M', '--deliver', 'pr')
        self.assertEqual(code, 0)
        root, options = started.call_args.args
        self.assertEqual(root.resolve(), self.root.resolve())
        self.assertEqual(
            (options.domain, options.name, options.results, options.title,
             options.drafts, options.cap, options.deliver),
            ('toy', NAME, (RESULT,), 'A title', 2, 5000000.0, delivery.PR))
        self.assertEqual(json.loads(output)['branch'], 'writeup/toy_bound')
        self.assertIn(
            'WRITE-UP toy_bound: 1 result(s), 1 draft(s), 1 review(s), ',
            errors)
        self.assertIn(
            'Delivered on writeup/toy_bound. Ended: the paper is '
            'delivered', errors)

    def test_the_notes_of_a_person(self):
        notes = self.root / 'notes.md'
        notes.write_text('The first note,\non two lines.\n\n\nAnother.\n')
        _, started = self.start('--notes', str(notes))
        self.assertEqual(started.call_args.args[1].notes,
                         ('The first note, on two lines.', 'Another.'))
        notes.write_text(' \n')
        for path, said in ((notes, 'is empty'), (self.root / 'no', 'No such')):
            (code, output, _), started = self.start('--notes', str(path))
            self.assertEqual(code, 2)
            started.assert_not_called()
            self.assertIn(said, output)

    def test_the_defaults(self):
        _, started = self.start()
        options = started.call_args.args[1]
        self.assertEqual(
            (options.results, options.title, options.drafts, options.notes,
             options.cap, options.deliver, options.update),
            ((), '', writeup.DRAFTS, (), None, delivery.COMMIT, False))

    def test_an_update(self):
        _, started = self.start('--update')
        self.assertTrue(started.call_args.args[1].update)

    def test_a_paper_that_is_not_delivered_is_an_error(self):
        (code, _, errors), _ = self.start(outcome=self.outcome(
            delivered=None, paused=True, ended='the switch runs/PAUSED is set'))
        self.assertEqual(code, 1)
        self.assertIn('Not delivered. Ended: the switch', errors)
        self.assertIn('PAUSED: remove runs/PAUSED', errors)

    def test_an_estimate_starts_nothing(self):
        (code, output, _), started = self.start('--estimate')
        self.assertEqual(code, 0)
        started.assert_not_called()
        self.assertIn('1 result(s) of toy that a paper may cover:', output)
        self.assertIn(f'  {RESULT}\tL1\tagent\tverified\t', output)
        self.assertIn(
            'At most 7 run(s): one Comparator, 3 of the writer and 3 of '
            'the verifier.', output)
        (_, output, _), _ = self.start('--estimate', '--results', RESULT,
                                       '--title', 'A title', '--drafts', '1')
        self.assertIn(
            'At most 2 run(s): 1 of the writer and 1 of the '
            'verifier.', output)

    def test_what_the_pipeline_refuses_is_reported(self):
        code, output, _ = self.main('auto-writeup', 'toy', 'Toy-Bound')
        self.assertEqual(code, 2)
        self.assertIn('error: the name of a paper is', output)


class BuildWriteupTest(_Commands):
    """``build-writeup``."""

    def setUp(self):
        super().setUp()
        writeups_test.write_paper(self.root)
        self.tools = writeup_build_test.Tools()

    def build(self, name: str = NAME, missing=()) -> tuple[int, str, str]:
        """Runs the command with stand-in tools."""
        real = writeup_build.rebuild

        def rebuild(root, name):
            return real(root, name, self.tools, {})

        with mock.patch.object(writeup_build, 'rebuild', rebuild), \
                mock.patch.object(writeup_build, 'missing_tools',
                                  return_value=list(missing)):
            return self.main('build-writeup', name)

    def test_a_paper_is_built_again(self):
        writeups_test.write_result(self.root, status='approved')
        code, output, _ = self.build()
        self.assertEqual(code, 0, output)
        self.assertEqual(len(self.tools.named('pdflatex')), 4)
        top = self.root / writeups.folder(NAME)
        self.assertIn(
            'built loopgt_research_papers/toy_bound/paper.pdf, sha256 ' +
            writeups.sha256(top / writeups.PDF_NAME), output)
        self.assertIn('No verifier has accepted this source', output)
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])

    def test_a_machine_without_tex(self):
        code, output, _ = self.build(missing=['pdflatex'])
        self.assertEqual(code, 2)
        self.assertIn('error: the build of a paper needs pdflatex', output)
        self.assertEqual(self.tools.calls, [])

    def test_a_paper_that_is_not_there(self):
        code, output, _ = self.build('other')
        self.assertEqual(code, 2)
        self.assertIn('error: ', output)
        self.assertIn('README.md cannot be read', output)


class StatusTest(_Commands):
    """The ledger reads the papers."""

    def test_a_paper_out_of_date_fails_the_ledger(self):
        writeups_test.write_paper(self.root)
        path = self.root / writeups.folder(NAME) / writeups.README_NAME
        path.write_text(path.read_text().replace('| L1 | agent |',
                                                 '| L1 | human |'))
        _, output, _ = self.main('status')
        self.assertIn(
            'loopgt_research_papers/toy_bound: README.md is not what the '
            'records give', output)

    def test_a_paper_whose_result_fell_to_a_draft_is_reported(self):
        writeups_test.write_paper(self.root)
        (self.root / 'sealed.lock').unlink()
        _, output, _ = self.main('status')
        self.assertIn(
            'loopgt_research_papers/toy_bound: better_bound: its review '
            'level is draft', output)


if __name__ == '__main__':
    unittest.main()
