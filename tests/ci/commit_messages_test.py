"""Tests for ci.gate.commit_messages."""

import contextlib
import io
import unittest
from unittest import mock

from ci.gate import commit_messages
from ci.gate import maintainers
from tests import git_fixture

_LONG_SUBJECT = ('Add the claim series_parallel_lower_bound: a 60-player '
                 'symmetric series-parallel network game')


class MessageTest(unittest.TestCase):
    """The rules on one message."""

    def test_good_messages(self):
        for message in ('Fix the audit.', 'Fix the audit\n',
                        'Add the claim x.\n\nIt is new. The audit proves it.\n',
                        'Add a claim\n\nThe bound is 1.43 > 27/19, see '
                        '`Claims/X.lean`.'):
            self.assertEqual(commit_messages.failures(message), [], message)
            self.assertEqual(commit_messages.remarks(message), [], message)

    def test_long_subject_fails(self):
        self.assertEqual(
            commit_messages.failures(_LONG_SUBJECT),
            [f'the subject has {len(_LONG_SUBJECT)} characters, more than 72'])
        self.assertEqual(commit_messages.failures('x' * 72), [])

    def test_missing_blank_line_is_only_a_remark(self):
        self.assertEqual(commit_messages.failures('Subject\nBody.'), [])
        self.assertEqual(commit_messages.remarks('Subject\nBody.'),
                         ['the subject is not followed by a blank line'])

    def test_three_sentences_are_only_a_remark(self):
        self.assertEqual(commit_messages.failures('S\n\nOne. Two! Three?'), [])
        self.assertEqual(
            commit_messages.remarks('S\n\nOne. Two! Three?'),
            ['the body has 3 sentences, more than 2 (a heuristic count)'])

    def test_empty_message_is_only_a_remark(self):
        self.assertEqual(commit_messages.failures('\n'), [])
        self.assertEqual(commit_messages.remarks('\n'),
                         ['the message is empty'])

    def test_trailers_pass(self):
        message = ('Subject\n\nBody.\n\nReviewed-by: Someone '
                   '<someone@example.com>\nSigned-off-by: Someone\n')
        self.assertEqual(commit_messages.failures(message), [])
        # Trailer lines are not counted as sentences of the body.
        self.assertEqual(commit_messages.remarks(message), [])
        self.assertEqual(
            commit_messages.trailers('Subject\n\nFixes: the audit.'),
            ['Fixes: the audit.'])

    def test_colon_in_text_is_no_trailer(self):
        for message in ('Prove the bound: a short proof', 'Subject\n\n'
                        'The claim says: the bound holds.',
                        'Subject\n\nNote: the proof is new.'):
            self.assertEqual(commit_messages.trailers(message), [], message)

    def test_sentence_ends(self):
        count = commit_messages.count_sentences
        self.assertEqual(count(''), 0)
        self.assertEqual(count('No full stop'), 1)
        self.assertEqual(count('One. two is lower case.'), 1)
        self.assertEqual(count('It holds (see Lemma 2.) Then more.'), 2)
        self.assertEqual(count('Ends with `code`. Next one.'), 2)
        self.assertEqual(count('It holds. 27/19 is less.'), 2)
        self.assertEqual(count('Proofs.lean and 1.43 stay one sentence.'), 1)

    def test_initials_and_listed_abbreviations_end_no_sentence(self):
        count = commit_messages.count_sentences
        self.assertEqual(count('B. Hao and C. Michini, Thm. 2, prove it.'), 1)
        self.assertEqual(count('Use e.g. Lemma 3 and cf. Sec. 4 here.'), 1)
        self.assertEqual(count('Kleer et al. Theorem 8 gives it.'), 1)
        # Other abbreviations count, as the module docstring says.
        self.assertEqual(count('See Math. Program. 203 there.'), 3)


class GateTest(git_fixture.GitTestCase):
    """The check over the commits of a pull request."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({'a.txt': 'a\n'}, 'Start.')
        patcher = mock.patch.object(maintainers,
                                    'load',
                                    return_value=frozenset({'owner'}))
        patcher.start()
        self.addCleanup(patcher.stop)

    def _main(self, branch: str, author: str = 'owner') -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = commit_messages.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD',
                '--branch', branch, '--author', author
            ])
        return code, output.getvalue()

    def test_a_bad_message_fails_under_the_strict_rules(self):
        self.commit({'b.txt': 'b\n'}, 'Add b.')
        bad = self.commit({'c.txt': 'c\n'}, _LONG_SUBJECT)
        found = commit_messages.check(self.root, self.base, 'HEAD')
        self.assertEqual(list(found), [bad])
        self.assertTrue(found[bad].failures)
        for branch, author in (('agent/x', 'owner'), ('fix', 'outsider')):
            code, output = self._main(branch, author)
            self.assertEqual(code, 1)
            self.assertIn('FAIL', output)
            self.assertIn(bad[:12], output)

    def test_long_bodies_pass_under_the_strict_rules(self):
        wordy = self.commit({'b.txt': 'b\n'}, 'Add b\n\nOne. Two. Three.')
        run_on = self.commit({'c.txt': 'c\n'}, 'Add c\nwithout a blank line')
        found = commit_messages.check(self.root, self.base, 'HEAD')
        self.assertEqual(list(found), [wordy, run_on])
        self.assertEqual(found[wordy].failures, [])
        code, output = self._main('agent/x')
        self.assertEqual(code, 0, output)
        self.assertNotIn('FAIL', output)
        self.assertIn('Reported, never a failure', output)
        self.assertIn('the body has 3 sentences', output)
        self.assertIn('not followed by a blank line', output)

    def test_a_maintainers_pull_request_is_only_reported(self):
        self.commit({'c.txt': 'c\n'}, _LONG_SUBJECT)
        code, output = self._main('owner-work')
        self.assertEqual(code, 0)
        self.assertNotIn('FAIL', output)
        self.assertIn('the subject has', output)

    def test_good_messages_pass(self):
        self.commit({'b.txt': 'b\n'}, 'Add b\n\nIt is needed. Nothing else.')
        code, output = self._main('agent/x')
        self.assertEqual(code, 0, output)
        self.assertNotIn('Reported', output)


if __name__ == '__main__':
    unittest.main()
