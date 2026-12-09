"""Tests for loopgt.pipelines.literature with a scripted Reviewer."""

import shutil
import unittest

from loopgt.pipelines import literature
from loopgt.pipelines import scout
from loopgt.records import frontier
from loopgt.records import statement
from tests import fake_repo

_FOLDER = 'notes/sources/toy'
_STATEMENT = statement.parse(
    'the_gap.md', '# The gap of the toy games\n\n## Question\n\nIs the price '
    'of anarchy of the toy games below $2$?\n\n## Definitions\n\nAs in the '
    'Setup.\n\n## Answered when\n\nAn upper bound below $2$.\n\n## Hints\n\n'
    'Use the potential.\n')
_LOWER = ('$3/2$: A. Smith, *Bounds*, https://doi.org/10.1000/bounds, '
          'Theorem 2 (read).')
_UPPER = '$2$: B. Jones, *More bounds*, arXiv:2301.01234, Section 3 (read).'
_TEXT = 'A. Smith, *Bounds*, https://doi.org/10.1000/bounds.'


def _report(answered='no', lower=_LOWER, upper=_UPPER, without=()):
    """Returns a report with these sections."""
    bodies = {
        literature.ANSWERED:
            (f'ANSWERED: {answered}\n\n{_TEXT}' if answered else _TEXT),
        literature.LOWER: lower,
        literature.UPPER: upper,
    }
    parts = ['# Literature for `the_gap`']
    for title in literature.SECTIONS:
        if title not in without:
            parts.append(f'## {title}\n\n{bodies.get(title, "Text.")}')
    return '\n\n'.join(parts) + '\n'


class ReadReportTest(unittest.TestCase):
    """What a report says."""

    def test_an_open_question_has_its_bounds(self):
        found = literature.read_report(_report())
        self.assertEqual(found, literature.Report(False, _LOWER, _UPPER, ()))

    def test_an_answered_question_says_so(self):
        for word in ('yes', 'YES', 'Yes'):
            found = literature.read_report(_report(answered=word))
            self.assertIs(found.answered, True)
            self.assertEqual(found.problems, ())

    def test_a_side_may_have_no_bound(self):
        for line in ('None known.', 'none known', 'None known'):
            found = literature.read_report(_report(lower=line))
            self.assertEqual((found.lower, found.upper, found.problems),
                             (literature.NONE_KNOWN, _UPPER, ()))

    def test_a_question_may_ask_for_no_value(self):
        found = literature.read_report(
            _report(lower=literature.NO_VALUE, upper=literature.NO_VALUE))
        self.assertEqual((found.lower, found.upper, found.problems),
                         (literature.NO_VALUE, literature.NO_VALUE, ()))

    def test_one_side_alone_cannot_ask_for_no_value(self):
        found = literature.read_report(_report(lower=literature.NO_VALUE))
        self.assertEqual(len(found.problems), 1)
        self.assertIn('the other does not', found.problems[0])

    def test_a_missing_section_is_a_problem(self):
        for title in literature.SECTIONS:
            found = literature.read_report(_report(without=(title,)))
            self.assertEqual(found.problems, (f'it has no section "{title}"',),
                             title)
        found = literature.read_report(_report(without=(literature.ANSWERED,)))
        self.assertIsNone(found.answered)
        found = literature.read_report(_report(without=(literature.LOWER,)))
        self.assertEqual((found.lower, found.upper), ('', _UPPER))

    def test_the_first_line_of_the_first_section_is_the_verdict(self):
        for word in ('', 'partly', 'no, but'):
            found = literature.read_report(_report(answered=word))
            self.assertIsNone(found.answered, word)
            self.assertEqual(len(found.problems), 1, word)
            self.assertIn('does not start with the line', found.problems[0])
        later = _report().replace('ANSWERED: no\n\n' + _TEXT,
                                  _TEXT + '\n\nANSWERED: no')
        self.assertIsNone(literature.read_report(later).answered)

    def test_a_bound_names_a_source_with_a_link(self):
        found = literature.read_report(_report(upper='$2$: Jones, Section 3.'))
        self.assertEqual((found.lower, found.upper), (_LOWER, ''))
        self.assertEqual(len(found.problems), 1)
        self.assertIn('"Upper bound" names no source', found.problems[0])
        found = literature.read_report(_report(lower=''))
        self.assertEqual(found.lower, '')
        self.assertIn('"Lower bound" is empty', found.problems[0])

    def test_a_bound_must_fit_the_list_of_open_questions(self):
        broken = r'$\undefinedmacro{1}$: Jones, arXiv:2301.01234.'
        self.assertTrue(frontier.problems(broken))
        found = literature.read_report(_report(upper=broken))
        self.assertEqual(found.upper, '')
        self.assertTrue(found.problems)
        self.assertTrue(
            all('"Upper bound"' in problem for problem in found.problems))


class _Reviewer:
    """Plays the Reviewer of a search.

    Attributes:
        prompt: Its prompt, or None if it did not start.
        before: The files of the domain's sources when it started.
    """

    def __init__(self, report=None, during=None, exit_code=0):
        """Initializes the stand-in.

        Args:
            report: The report it writes; '' writes none.
            during: What it does, given the root, after it wrote its files.
            exit_code: Its exit code.
        """
        self._report = _report() if report is None else report
        self._during = during
        self._exit_code = exit_code
        self.prompt = None
        self.before = None

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        self.before = {
            path.name: path.read_text() for path in (cwd / _FOLDER).iterdir()
        }
        (cwd / _FOLDER / 'smith_2010_bounds.pdf').write_bytes(b'%PDF-1.5\n')
        if self._report:
            (cwd / _FOLDER / 'the_gap_literature.md').write_text(self._report)
        if self._during:
            self._during(cwd)
        return self._exit_code


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SearchTest(fake_repo.TestCase):
    """A search of the literature, and what it leaves."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)

    def search(self, agent, **options):
        """Runs a search."""
        return literature.search(self.root,
                                 'toy',
                                 _STATEMENT,
                                 scout.ScoutOptions(**options),
                                 environ=fake_repo.ENVIRON,
                                 executor=agent,
                                 git_runner=fake_repo.git_runner,
                                 log=lambda message: None)

    def test_it_leaves_the_report_the_texts_and_the_statement(self):
        head = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        agent = _Reviewer()
        outcome = self.search(agent)
        self.assertEqual(outcome.problems, ())
        self.assertEqual((outcome.domain, outcome.question), ('toy', 'the_gap'))
        self.assertEqual(outcome.report, f'{_FOLDER}/the_gap_literature.md')
        self.assertEqual(outcome.found,
                         literature.Report(False, _LOWER, _UPPER, ()))
        self.assertEqual(outcome.fetched, (f'{_FOLDER}/smith_2010_bounds.pdf',))
        self.assertFalse(outcome.voided)
        self.assertEqual(outcome.kept,
                         f'runs/{outcome.run_id}/the_gap_literature.md')
        self.assertEqual((self.root / outcome.kept).read_text(), _report())
        # Nothing is committed, and git sees nothing changed.
        self.assertEqual(fake_repo.git(self.root, 'rev-parse', 'HEAD'), head)
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_the_reviewer_reads_the_statement_without_its_hints(self):
        agent = _Reviewer()
        self.search(agent)
        self.assertIn(literature.PROMPT, agent.prompt)
        self.assertIn('Is the price of anarchy of the toy games below $2$?',
                      agent.prompt)
        self.assertIn('An upper bound below $2$.', agent.prompt)
        self.assertIn(f'{_FOLDER}/the_gap_literature.md', agent.prompt)
        self.assertNotIn('potential', agent.prompt)
        # The statement is beside the report before the run starts, without
        # its hints: the two are the source of the Setup.
        self.assertEqual(agent.before,
                         {'the_gap_statement.md': _STATEMENT.public()})
        self.assertNotIn('potential', _STATEMENT.public())
        for name in ('the_gap_statement.md', 'the_gap_literature.md'):
            self.assertIn(f'{_FOLDER}/{name}',
                          literature.source('toy', 'the_gap'))

    def test_a_run_without_a_report_has_problems(self):
        outcome = self.search(_Reviewer(report=''))
        self.assertIsNone(outcome.found)
        self.assertEqual(outcome.kept, '')
        self.assertEqual(outcome.problems,
                         (f'the run wrote no {_FOLDER}/the_gap_literature.md',))

    def test_the_problems_of_the_report_are_the_search_s(self):
        outcome = self.search(_Reviewer(report=_report(answered='')))
        self.assertIsNone(outcome.found.answered)
        self.assertEqual(len(outcome.problems), 1)
        self.assertTrue(outcome.problems[0].startswith(
            f'{_FOLDER}/the_gap_literature.md: its section "Answered"'))

    def test_a_run_that_changes_the_repository_has_problems(self):

        def during(root):
            (root / 'README.md').write_text('Changed.\n')

        outcome = self.search(_Reviewer(during=during))
        self.assertEqual(len(outcome.problems), 1)
        self.assertIn('changed files outside notes/sources/: README.md',
                      outcome.problems[0])

    def test_a_failed_run_has_problems(self):
        outcome = self.search(_Reviewer(exit_code=3))
        self.assertTrue(
            any('ended with status' in problem for problem in outcome.problems))

    def test_an_earlier_report_does_not_count_as_this_run_s(self):
        folder = self.root / _FOLDER
        folder.mkdir(parents=True)
        (folder / 'the_gap_literature.md').write_text(_report())
        outcome = self.search(_Reviewer(report=''))
        self.assertIsNone(outcome.found)
        self.assertEqual(outcome.problems,
                         (f'the run wrote no {_FOLDER}/the_gap_literature.md',))


if __name__ == '__main__':
    unittest.main()
