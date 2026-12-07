"""Tests for loopgt.pipelines.challenge_sources with a scripted reviewer."""

import json
import shutil
import unittest
from unittest import mock

from loopgt.core import seal
from loopgt.pipelines import challenge_sources
from loopgt.pipelines import delivery
from loopgt.records import sources
from tests import fake_repo

_FOLDER = 'domains/toy/challenges/worst_ratio'
_LEE = {
    'authors': ['C. Lee'],
    'title': 'Efficient Fixed Points',
    'venue': 'Preprint',
    'year': 2012,
    'doi': None,
    'arxiv': '1201.00001',
    'links': ['https://arxiv.org/abs/1201.00001'],
    'read': 'abstract',
    'note': 'The review read the abstract only.',
}
_ENTRY = 'C. Lee, "Efficient Fixed Points", arXiv:1201.00001 (2012).'


class _Writer:
    """Plays the Setup Reviewer that writes a challenge's records.

    Attributes:
        prompts: Its prompts.
    """

    def __init__(self, records=(_LEE,), listed=(_ENTRY,), during=None):
        self._records = list(records)
        self._listed = None if listed is None else list(listed)
        self._during = during
        self.prompts = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.prompts.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        folder = cwd / _FOLDER
        folder.mkdir(parents=True, exist_ok=True)
        (folder / 'sources.json').write_text(
            json.dumps({'sources': self._records}, indent=2))
        if self._listed is not None:
            (folder / 'unverified.json').write_text(
                sources.render_unverified(self._listed))
        if self._during:
            self._during(cwd)
        return 0


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class ChallengeSourcesTest(fake_repo.TestCase):
    """A sealed challenge without records of its sources."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        fake_repo.write_challenge(self.root)
        fake_repo.init_git(self.root)
        sealed = mock.patch.object(challenge_sources.seal,
                                   'level',
                                   side_effect=lambda root, unit: seal.AGENT)
        sealed.start()
        self.addCleanup(sealed.stop)

    def _run(self, agent, questions=(), deliver=delivery.NONE):
        return challenge_sources.challenge_sources(
            self.root,
            'toy',
            questions,
            challenge_sources.ChallengeSourcesOptions(deliver=deliver),
            environ=fake_repo.ENVIRON,
            executor=agent,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)

    def test_the_records_are_written_and_committed(self):
        self.assertEqual(challenge_sources.missing(self.root, 'toy'),
                         ['worst_ratio'])
        agent = _Writer()
        outcome = self._run(agent, deliver=delivery.COMMIT)
        (written,) = outcome.written
        self.assertEqual(
            (written.question, written.records, written.unverified),
            ('worst_ratio', 1, 1))
        self.assertIn('Search for nothing', agent.prompts[0])
        files = fake_repo.git(self.root, 'show', '--name-only', '--format=',
                              outcome.delivered.commits[0]).split()
        self.assertIn(f'{_FOLDER}/sources.json', files)
        self.assertIn(f'{_FOLDER}/unverified.json', files)
        self.assertIn('domains/toy/runs.json', files)
        self.assertTrue(outcome.delivered.branch.startswith('records/toy-'))
        self.assertEqual(challenge_sources.missing(self.root, 'toy'), [])

    def test_an_unverified_source_without_a_record_is_refused(self):
        with self.assertRaisesRegex(challenge_sources.ChallengeSourcesError,
                                    'no record for the unverified source'):
            self._run(_Writer(listed=(_ENTRY, 'Someone, "Else" (1999).')))

    def test_a_run_that_changes_another_file_is_refused(self):

        def edit(root):
            (root / 'domains/toy/challenges/worst_ratio.json').write_text('{}')

        with self.assertRaisesRegex(challenge_sources.ChallengeSourcesError,
                                    'worst_ratio.json'):
            self._run(_Writer(during=edit))

    def _commit_list(self, listed):
        """Commits a list of unverified sources without records, as a seal
        of a draft older than its records leaves it."""
        folder = self.root / _FOLDER
        folder.mkdir(parents=True, exist_ok=True)
        (folder / 'unverified.json').write_text(
            sources.render_unverified(listed))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'List.')

    def test_a_list_without_records_is_kept_and_gets_them(self):
        self._commit_list([_ENTRY])
        self.assertEqual(challenge_sources.missing(self.root, 'toy'),
                         ['worst_ratio'])
        agent = _Writer(listed=None)
        outcome = self._run(agent, deliver=delivery.COMMIT)
        (written,) = outcome.written
        self.assertEqual((written.records, written.unverified, written.kept),
                         (1, 1, True))
        self.assertIn('Leave it as it is', agent.prompts[0])
        self.assertNotIn('Write domains/toy/challenges/worst_ratio/unverified',
                         agent.prompts[0])
        files = fake_repo.git(self.root, 'show', '--name-only', '--format=',
                              outcome.delivered.commits[0]).split()
        self.assertIn(f'{_FOLDER}/sources.json', files)
        self.assertNotIn(f'{_FOLDER}/unverified.json', files)

    def test_a_run_that_changes_the_kept_list_is_refused(self):
        self._commit_list([_ENTRY])
        with self.assertRaisesRegex(challenge_sources.ChallengeSourcesError,
                                    'changed .*unverified.json'):
            self._run(_Writer(listed=()))

    def test_a_kept_entry_without_a_record_is_refused(self):
        self._commit_list([_ENTRY, 'Someone, "Else" (1999).'])
        with self.assertRaisesRegex(challenge_sources.ChallengeSourcesError,
                                    'no record for the unverified source'):
            self._run(_Writer(listed=None))

    def test_a_challenge_with_records_is_not_written_again(self):
        folder = self.root / _FOLDER
        folder.mkdir(parents=True, exist_ok=True)
        (folder / 'sources.json').write_text('{"sources": []}')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Records.')
        agent = _Writer()
        with self.assertRaisesRegex(challenge_sources.ChallengeSourcesError,
                                    'no sealed challenge of toy without'):
            self._run(agent, questions=('worst_ratio',))
        self.assertEqual(agent.prompts, [])
        self.assertEqual(self._run(agent).written, ())


if __name__ == '__main__':
    unittest.main()
