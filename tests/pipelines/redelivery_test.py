"""Tests for loopgt.pipelines.redelivery.

Against a local bare remote.
"""

import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from loopgt.core import attestations
from loopgt.core import seal
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import redelivery
from loopgt.records import ledger
from loopgt.records import scaffold
from tests import fake_repo
from tests import git_fixture

_BRANCH = 'agent/toy-research-1123-0900'
_CLAIM_THEOREM = 'LoopGT.Toy.better_bound'
_BY_BOT = {
    'url': 'https://github.com/o/r/pull/8',
    'author': {
        'login': 'app/example-bot',
        'is_bot': True
    }
}


def _git(cwd: pathlib.Path, *args: str) -> str:
    completed = subprocess.run([
        'git', '-c', 'user.name=Other', '-c', 'user.email=other@example.com',
        '-c', 'commit.gpgsign=false', *args
    ],
                               cwd=cwd,
                               env=git_fixture.environment(),
                               check=True,
                               capture_output=True,
                               text=True)
    return completed.stdout.strip()


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RedeliverTest(fake_repo.TestCase):
    """An agent branch whose pull request fell behind main."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        outside = tempfile.TemporaryDirectory()
        self.addCleanup(outside.cleanup)
        self.outside = pathlib.Path(outside.name)
        self.pull_request = None
        self.calls = []
        self.before_push = None
        fake_repo.write_domain(self.root)
        (self.root / fake_repo.PROVED_FILE
        ).write_text('LoopGT.Toy.nonempty\nLoopGT.Toy.calibration\n' +
                     _CLAIM_THEOREM + '\n')
        fake_repo.init_git(self.root)
        self.origin = self.outside / 'origin.git'
        _git(self.outside, 'init', '-q', '--bare', '-b', 'main',
             str(self.origin))
        fake_repo.git(self.root, 'remote', 'add', 'origin', str(self.origin))
        _git(self.root, 'push', '-q', '-u', 'origin', 'main')
        fake_repo.git(self.root, 'switch', '-q', '-c', _BRANCH)
        fake_repo.write_claim(self.root)
        result = self.root / 'results' / 'better_bound'
        result.mkdir(parents=True)
        (result / 'result.json').write_text(
            json.dumps({
                'id': 'better_bound',
                'domain': 'toy',
                'status': 'candidate'
            }))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Add the claim.')
        _git(self.root, 'push', '-q', '-u', 'origin', _BRANCH)
        self.pushed = self._remote(_BRANCH)

    def _git_runner(self, argv, cwd, env=None):
        """Real git, pushes included; gh reports ``self.pull_request``."""
        argv = list(argv)
        self.calls.append((argv, env))
        if argv[:2] == ['git', 'push'] and self.before_push:
            self.before_push()
            self.before_push = None
        if argv[0] == 'gh':
            return 0, json.dumps(self.pull_request) if self.pull_request else ''
        if argv[0] == 'git':
            argv = [
                'git', '-c', 'user.name=Test', '-c',
                'user.email=test@example.com', '-c', 'commit.gpgsign=false',
                *argv[1:]
            ]
        return delivery.run_subprocess(
            argv, cwd,
            git_fixture.environment() if env is None else env)

    def _remote(self, branch: str) -> str:
        return _git(self.origin, 'rev-parse', branch)

    def _advance_main(self, files: dict[str, str]) -> str:
        """Merges another pull request into main on origin."""
        other = self.outside / 'other'
        if not other.exists():
            _git(self.outside, 'clone', '-q', str(self.origin), str(other))
        _git(other, 'switch', '-q', 'main')
        _git(other, 'pull', '-q', '--ff-only')
        for name, text in files.items():
            (other / name).parent.mkdir(parents=True, exist_ok=True)
            (other / name).write_text(text)
        _git(other, 'add', '-A')
        _git(other, 'commit', '-q', '-m', 'Merge another claim.')
        _git(other, 'push', '-q', 'origin', 'main')
        return _git(other, 'rev-parse', 'HEAD')

    def _redeliver(self, **kwargs) -> redelivery.Redelivered:
        options = {'environ': fake_repo.ENVIRON, **kwargs}
        return redelivery.redeliver(
            self.root,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=self._git_runner,
            log=lambda message: None,
            **options)

    def test_rebases_audits_and_pushes_with_a_lease(self):
        main = self._advance_main({'other.txt': 'other\n'})
        outcome = self._redeliver()
        self.assertTrue(outcome.rebased)
        self.assertEqual(outcome.base, main)
        self.assertEqual(outcome.replaced, self.pushed)
        self.assertEqual(self._remote(_BRANCH), outcome.head)
        self.assertEqual(_git(self.origin, 'merge-base', 'main', _BRANCH), main)
        self.assertEqual(outcome.audits['toy'][_CLAIM_THEOREM], 'proved')
        self.assertIsNone(outcome.identity)
        push = [argv for argv, env in self.calls if argv[1:2] == ['push']]
        self.assertIn(f'--force-with-lease={_BRANCH}:{self.pushed}', push[0])

    def test_branch_that_contains_main_is_taken_as_it_is(self):
        self._advance_main({'other.txt': 'other\n'})
        fake_repo.git(self.root, 'fetch', '-q', 'origin')
        fake_repo.git(self.root, 'rebase', '-q', 'origin/main')
        outcome = self._redeliver(branch=_BRANCH)
        self.assertFalse(outcome.rebased)
        self.assertEqual(self._remote(_BRANCH), outcome.head)

    def test_conflict_aborts_the_rebase_and_leaves_the_branch(self):
        self._advance_main({'results/better_bound/result.json': '{}\n'})
        head = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        with self.assertRaisesRegex(delivery.DeliveryError, 'aborted'):
            self._redeliver()
        self.assertEqual(fake_repo.git(self.root, 'rev-parse', 'HEAD'), head)
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        self.assertEqual(self._remote(_BRANCH), self.pushed)

    def test_failed_audit_pushes_nothing(self):
        self._advance_main({'other.txt': 'other\n'})
        (self.root / fake_repo.PROVED_FILE).write_text('LoopGT.Toy.nonempty\n')
        fake_repo.git(self.root, 'commit', '-q', '-am', 'Break the proof.')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'better_bound is not proved'):
            self._redeliver()
        self.assertEqual(self._remote(_BRANCH), self.pushed)

    def test_rejected_claim_need_not_be_proved(self):
        record = self.root / 'results' / 'better_bound' / 'result.json'
        record.write_text(json.dumps({'domain': 'toy', 'status': 'rejected'}))
        (self.root / fake_repo.PROVED_FILE).write_text('')
        fake_repo.git(self.root, 'commit', '-q', '-am', 'Reject the claim.')
        outcome = self._redeliver()
        self.assertEqual(self._remote(_BRANCH), outcome.head)

    def _push_round_from_elsewhere(self, name: str = 'Round 2.') -> str:
        """Delivers another round of the branch from another clone."""
        other = self.outside / 'elsewhere'
        if not other.exists():
            _git(self.outside, 'clone', '-q', str(self.origin), str(other))
            _git(other, 'switch', '-q', _BRANCH)
        _git(other, 'pull', '-q', '--ff-only')
        (other / 'round.txt').write_text(name)
        _git(other, 'add', '-A')
        _git(other, 'commit', '-q', '-m', name)
        _git(other, 'push', '-q', 'origin', _BRANCH)
        return self._remote(_BRANCH)

    def test_branch_behind_its_remote_is_brought_up_to_date(self):
        theirs = self._push_round_from_elsewhere()
        self._advance_main({'other.txt': 'other\n'})
        outcome = self._redeliver()
        self.assertEqual(outcome.replaced, theirs)
        self.assertEqual(
            _git(self.origin, 'log', '--format=%s', f'main..{_BRANCH}'),
            'Round 2.\nAdd the claim.')

    def test_diverged_branch_without_a_remote_round_is_refused(self):
        self._push_round_from_elsewhere()
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m',
                      'Local round.')
        with self.assertRaisesRegex(delivery.DeliveryError, 'lacks: Round 2.'):
            self._redeliver()
        self.assertEqual(fake_repo.git(self.root, 'log', '-1', '--format=%s'),
                         'Local round.')

    def test_lease_keeps_a_push_made_during_the_redelivery(self):
        self._advance_main({'other.txt': 'other\n'})
        pushed = []
        self.before_push = lambda: pushed.append(
            self._push_round_from_elsewhere('Round 3.'))
        with self.assertRaisesRegex(delivery.DeliveryError, 'stale info'):
            self._redeliver()
        self.assertEqual(self._remote(_BRANCH), pushed[0])

    def test_bot_rebases_and_pushes_as_the_bot(self):
        self._advance_main({'other.txt': 'other\n'})
        self.pull_request = _BY_BOT
        environ = {**fake_repo.bot_environ(self), 'PATH': os.environ['PATH']}
        outcome = self._redeliver(bot=True, environ=environ)
        self.assertEqual(outcome.identity, 'example-bot[bot]')
        self.assertEqual(outcome.pull_request, _BY_BOT['url'])
        for argv, env in self.calls:
            if argv[1:2] in (['push'], ['rebase'], ['fetch']):
                self.assertEqual(env['GIT_COMMITTER_NAME'], 'example-bot[bot]')
        self.assertEqual(
            _git(self.origin, 'log', '-1', '--format=%cn %an', _BRANCH),
            'example-bot[bot] Test')

    def test_pull_request_of_the_bot_needs_the_bot(self):
        self.pull_request = _BY_BOT
        with self.assertRaisesRegex(delivery.DeliveryError, 'add --bot'):
            self._redeliver()

    def test_refusals_before_anything_changes(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'agent run'):
            self._redeliver(environ={'LOOPGT_RUN_DIR': 'runs/x'})
        (self.root / 'stray.txt').write_text('x\n')
        with self.assertRaisesRegex(delivery.DeliveryError, 'uncommitted'):
            self._redeliver()
        (self.root / 'stray.txt').unlink()
        with self.assertRaisesRegex(delivery.DeliveryError, 'not an agent/'):
            self._redeliver(branch='main')
        self.assertEqual(self._remote(_BRANCH), self.pushed)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class IndexStageTest(fake_repo.TestCase):
    """A paper's branch whose index of the results misses what main
    brought."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        fake_repo.write_claim(self.root)
        result = self.root / 'results' / 'better_bound'
        result.mkdir(parents=True)
        (result / 'result.json').write_text(fake_repo.result_record(None))
        ledger.update_index(self.root)
        fake_repo.init_git(self.root)
        fake_repo.git(self.root, 'switch', '-q', '-c', 'paper/toy-1201-0000')
        self.repository = delivery.Repository(self.root, fake_repo.git_runner)

    def _bring_a_result(self) -> None:
        """Commits a second result without the index, as the merge of a
        solution brings one."""
        record = json.loads(fake_repo.result_record(None))
        record['id'] = 'second_bound'
        folder = self.root / 'results' / 'second_bound'
        folder.mkdir(parents=True)
        (folder / 'result.json').write_text(json.dumps(record))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Solve it')

    def test_the_index_is_regenerated_as_a_stage(self):
        self._bring_a_result()
        self.assertTrue(ledger.index_diff(self.root))
        self.assertTrue(redelivery.index_stage(self.repository))
        self.assertEqual(ledger.index_diff(self.root), [])
        self.assertEqual(
            fake_repo.git(self.root, 'log', '-1', '--format=%P').count(' '), 1)
        self.assertEqual(
            fake_repo.git(self.root, 'log', '-1', '--format=%B').splitlines(),
            ['Merge the index of the results', '', 'LoopGT-Stage: index'])
        self.assertEqual(
            fake_repo.git(self.root, 'show', '--format=', '--name-only',
                          'HEAD^2'), 'results/README.md')
        self.assertEqual(fake_repo.git(self.root, 'branch', '--show-current'),
                         'paper/toy-1201-0000')
        self.assertEqual(fake_repo.git(self.root, 'branch', '--list', 'seal/*'),
                         '')
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_an_index_that_is_right_gets_no_stage(self):
        head = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.assertFalse(redelivery.index_stage(self.repository))
        self.assertEqual(fake_repo.git(self.root, 'rev-parse', 'HEAD'), head)


class TouchedTest(fake_repo.TestCase):
    """Which domains a branch's changes make the redelivery audit."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        fake_repo.write_domain(self.root, 'other')
        result = self.root / 'results' / 'r'
        result.mkdir(parents=True)
        (result / 'result.json').write_text(json.dumps({'domain': 'other'}))

    def _touched(self, *changed: str):
        return redelivery.touched(self.root, changed, ['other', 'toy'])

    def test_files_of_one_domain(self):
        self.assertEqual(
            self._touched('domains/toy/claims/c.json', 'results/r/claim.md',
                          'lean/LoopGT/Domains/Toy/Proofs.lean'),
            (['other', 'toy'], {'toy:c', 'other:r'}))
        self.assertEqual(self._touched('lean/LoopGT/Domains/Toy.lean'),
                         (['toy'], set()))

    def test_shared_lean_files_audit_every_domain(self):
        for path in ('lean/LoopGT/Core.lean', 'lakefile.toml',
                     'registry/literature_axioms.json'):
            self.assertEqual(self._touched(path), (['other', 'toy'], set()))

    def test_other_files_audit_nothing(self):
        self.assertEqual(self._touched('docs/x.md', 'results/README.md'),
                         ([], set()))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class StaleRebaseTest(fake_repo.TestCase):
    """A paper's rebase after which a sealed claim would be stale."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.init_git(self.root)
        self.git('switch', '-q', '-c', 'paper/toy-1201-0000')
        fake_repo.write_claim(self.root)
        statement = (self.root /
                     'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean')
        statement.write_text('module\n\npublic import LoopGT.Domains.Toy.Setup'
                             '\n\ndef Stmt_claim : Prop := True\n')
        seal.seal(self.root,
                  'toy:better_bound',
                  fake_repo.review(self.root, 'toy:better_bound').run_id,
                  runner=fake_repo.lean_ok)
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Seal the claim')
        self.tip = self.git('rev-parse', 'HEAD')
        self.lines = []

    def git(self, *args: str) -> str:
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def _main(self, setup_text: str) -> None:
        """Gives main a Setup with this text, sealed again by its owner."""
        self.git('switch', '-q', 'main')
        seal.unseal(self.root, 'toy')
        (self.root /
         'lean/LoopGT/Domains/Toy/Setup.lean').write_text(setup_text)
        with fake_repo.at('2026-12-02T00:00:00+00:00'):
            seal.seal(self.root,
                      'toy',
                      fake_repo.review(self.root, 'toy').run_id,
                      runner=fake_repo.lean_ok)
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Seal the Setup again')
        self.git('update-ref', 'refs/remotes/origin/main', 'main')
        self.git('switch', '-q', 'paper/toy-1201-0000')

    def _rebase(self) -> bool:
        return redelivery.rebase_paper(delivery.Repository(
            self.root, fake_repo.git_runner),
                                       self.lines.append,
                                       fetch=False)

    def test_a_claim_on_what_changed_is_not_rebased(self):
        self._main('def setup := 2\n')
        self.assertEqual(redelivery.stale_claims(self.root), {})
        with self.assertRaisesRegex(
                delivery.DeliveryError,
                'toy:better_bound: lean/LoopGT/Domains/Toy/Setup.lean, which '
                'it imports, changed after its seal'):
            self._rebase()
        # The branch is as it was.
        self.assertEqual(self.git('rev-parse', 'HEAD'), self.tip)
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_a_claim_on_what_stayed_is_rebased(self):
        # The owner sealed the Setup again as it was: nothing that the claim
        # rests on changed, so the seals merge.
        self._main(
            (self.root / 'lean/LoopGT/Domains/Toy/Setup.lean').read_text())
        self.assertTrue(self._rebase())
        self.assertTrue(
            any('resolved sealed.lock' in line for line in self.lines),
            self.lines)
        self.assertEqual(redelivery.stale_claims(self.root), {})
        self.assertEqual(seal.level(self.root, 'toy:better_bound'), seal.AGENT)

    def test_a_claim_stale_before_the_rebase_does_not_stop_it(self):
        # The claim rests on a Setup that was unsealed on the branch: it is
        # stale there already, which the rebase does not change.
        seal.unseal(self.root, 'toy')
        self.git('commit', '-q', '-a', '-m', 'Unseal the Setup')
        self.assertIn('toy:better_bound', redelivery.stale_claims(self.root))
        self.git('switch', '-q', 'main')
        (self.root / 'other.txt').write_text('Merged elsewhere.\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Change main')
        self.git('update-ref', 'refs/remotes/origin/main', 'main')
        self.git('switch', '-q', 'paper/toy-1201-0000')
        self.assertTrue(self._rebase())


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class StaleOnMainTest(fake_repo.TestCase):
    """Branches made before the owner left a seal stale on main, by a change
    of content or by a revoke, as the procedure for stale seals does."""

    _BRANCHES = ('paper/toy-1201-0000', _BRANCH)
    _SOLUTION = 'worst_ratio_lower_17_over_12'

    def git(self, *args: str) -> str:
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def _branches(self) -> None:
        """Makes the branches from main, each with a commit that touches
        nothing of the seals."""
        fake_repo.init_git(self.root)
        for branch in self._BRANCHES:
            self.git('switch', '-q', '-c', branch, 'main')
            (self.root / 'notes.txt').write_text(f'{branch}\n')
            self.git('add', '-A')
            self.git('commit', '-q', '-m', 'Work elsewhere')
        self.git('switch', '-q', 'main')

    def _rebase_each(self, stale: str) -> None:
        """Commits the owner's change as origin/main, in which ``stale`` is
        stale, and rebases each branch onto it."""
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'The owner\'s change')
        self.git('update-ref', 'refs/remotes/origin/main', 'main')
        repository = delivery.Repository(self.root, fake_repo.git_runner)
        self.assertIn(stale, redelivery.stale_upstream(repository))
        for branch in self._BRANCHES:
            with self.subTest(branch=branch):
                self.git('switch', '-q', branch)
                if branch.startswith(delivery.PAPER_PREFIX):
                    rebased = redelivery.rebase_paper(repository,
                                                      lambda line: None,
                                                      fetch=False)
                else:
                    rebased = redelivery._rebase(repository)  # pylint: disable=protected-access
                self.assertTrue(rebased)
                self.assertEqual(self.git('merge-base', 'origin/main', 'HEAD'),
                                 self.git('rev-parse', 'origin/main'))
                self.assertIn(stale, redelivery.stale_claims(self.root))

    def test_a_claim_that_main_leaves_stale_stops_no_branch(self):
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_claim(self.root)
        (self.root /
         'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean').write_text(
             'module\n\npublic import LoopGT.Domains.Toy.Setup\n\n'
             'def Stmt_claim : Prop := True\n')
        seal.seal(self.root,
                  'toy:better_bound',
                  fake_repo.review(self.root, 'toy:better_bound').run_id,
                  runner=fake_repo.lean_ok)
        self._branches()
        # The owner changes the Setup on main, and leaves the claim stale,
        # its result lowered, until it is sealed again.
        seal.unseal(self.root, 'toy')
        (self.root /
         'lean/LoopGT/Domains/Toy/Setup.lean').write_text('def setup := 2\n')
        with fake_repo.at('2026-12-02T00:00:00+00:00'):
            seal.seal(self.root,
                      'toy',
                      fake_repo.review(self.root, 'toy').run_id,
                      runner=fake_repo.lean_ok)
        self._rebase_each('toy:better_bound')

    def test_a_revoke_on_main_stops_no_branch(self):
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / fake_repo.PROVED_FILE
        ).write_text('LoopGT.Toy.WorstRatioLower17Over12.solution\n')
        entry = seal.seal_derived(self.root,
                                  f'toy:{self._SOLUTION}',
                                  runner=fake_repo.lean_from_proved_file)
        self._branches()
        # The owner revokes the calibration that the solution relies on.
        seal.revoke(self.root, entry['relies_on'][0], 'A target is too weak.')
        self._rebase_each(f'toy:{self._SOLUTION}')


def _entry(digit: str) -> dict:
    """A seal entry whose one file has a digest of one repeated digit."""
    return {'files': {'x': digit * 64}, 'imports': {}}


def _lock(**units: str) -> str:
    """A lock without records: the units, each with ``_entry`` of its
    digit."""
    return _locked(units)


def _record(unit: str, digit: str, second: int = 0) -> tuple[str, dict]:
    """A calibration record about a unit's ``_entry`` of a digit, by its
    key, with every field that the strict parse of the lock asks for."""
    record = {
        'kind': 'calibration',
        'unit': unit,
        'origin': 'attest',
        'recorded_at': f'2026-12-01T00:00:{second:02d}+00:00',
        'content': _entry(digit)['files'],
        'imports': {},
        'files': {
            'm': 'a' * 64
        },
        'review': {
            'run_id': f'20261201T0000{second:02d}Z-setup_reviewer-fake-0',
            'backend': 'fake',
            'model': None,
            'endpoint': None,
            'file': 'review.md',
            'sha256': 'b' * 64
        },
    }
    return attestations.key_of(record), record


def _locked(units: dict[str, str], *records: tuple[str, dict]) -> str:
    """A lock of schema 2: the units of ``_lock``, and the records."""
    return json.dumps({
        'attestations': dict(records),
        'schema': 2,
        'units': {
            name: _entry(digit) for name, digit in units.items()
        }
    })


class PaperMergeTest(unittest.TestCase):
    """How a paper's rebase resolves its conflicts."""

    def test_seals_are_merged_by_unit(self):
        merged = redelivery.merge_seals(_lock(toy='1'), _lock(toy='1', a='2'),
                                        _lock(toy='1', b='3'))
        self.assertEqual(
            json.loads(merged)['units'],
            json.loads(_lock(toy='1', a='2', b='3'))['units'])
        # A lock that one side adds, with no ancestor.
        self.assertEqual(
            json.loads(redelivery.merge_seals('', _lock(a='2'),
                                              _lock(b='3')))['units'],
            json.loads(_lock(a='2', b='3'))['units'])
        # A unit that only one side changes or removes.
        self.assertEqual(
            json.loads(
                redelivery.merge_seals(_lock(a='1', b='1'), _lock(a='2', b='1'),
                                       _lock(a='1')))['units'],
            json.loads(_lock(a='2'))['units'])
        self.assertTrue(merged.endswith('}\n'))

    def test_a_unit_that_both_sides_change_stays_a_conflict(self):
        for theirs in (_lock(a='3'), _lock()):
            with self.subTest(theirs=theirs):
                self.assertIsNone(
                    redelivery.merge_seals(_lock(a='1'), _lock(a='2'), theirs))
        self.assertIsNone(redelivery.merge_seals('', _lock(a='2'),
                                                 _lock(a='3')))
        self.assertIsNone(redelivery.merge_seals('', 'not JSON', _lock()))
        # A side of schema 1, from before the records, does not read.
        self.assertIsNone(
            redelivery.merge_seals(
                '',
                json.dumps({'units': {
                    'a': {
                        'files': _entry('1')['files']
                    }
                }}), _lock(b='2')))

    def test_records_are_merged_by_key(self):
        first, second = _record('toy@q', '1'), _record('toy@r', '2')
        merged = json.loads(
            redelivery.merge_seals(_lock(toy='1'),
                                   _locked({
                                       'toy': '1',
                                       'toy@q': '1'
                                   }, first),
                                   _locked({
                                       'toy': '1',
                                       'toy@r': '2'
                                   }, second)))
        self.assertEqual(merged['schema'], 2)
        self.assertEqual(merged['attestations'], dict([first, second]))
        self.assertEqual(sorted(merged['units']), ['toy', 'toy@q', 'toy@r'])
        # A record that one side has is kept.
        self.assertEqual(
            json.loads(
                redelivery.merge_seals(_lock(toy='1'),
                                       _locked({'toy': '1'}, first),
                                       _lock(toy='1', b='2')))['attestations'],
            dict([first]))

    def test_a_record_that_both_sides_change_stays_a_conflict(self):
        name, record = _record('toy@q', '1')
        other = dict(record, content={'x': '2' * 64})
        self.assertIsNone(
            redelivery.merge_seals('', _locked({'toy@q': '1'}, (name, record)),
                                   _locked({'toy@q': '1'}, (name, other))))

    def test_two_records_in_force_of_one_unit_are_a_conflict(self):
        first, second = _record('toy@q', '1'), _record('toy@q', '1', 1)
        base = _locked({'toy@q': '1'})
        self.assertIsNone(
            redelivery.merge_seals(base, _locked({'toy@q': '1'}, first),
                                   _locked({'toy@q': '1'}, second)))
        # One about other content is not in force: the unit is sealed on
        # another version.
        stale = _record('toy@q', '2', 2)
        self.assertIsNotNone(
            redelivery.merge_seals(base, _locked({'toy@q': '1'}, first),
                                   _locked({'toy@q': '1'}, stale)))
        # Nor is one that a revoke withdraws.
        withdrawal = {
            'kind': 'revoke',
            'unit': 'toy@q',
            'revokes': first[0],
            'reason': 'A wrong floor.',
            'recorded_at': '2026-12-01T00:01:00+00:00'
        }
        self.assertIsNotNone(
            redelivery.merge_seals(
                base,
                _locked({'toy@q': '1'}, first,
                        (attestations.key_of(withdrawal), withdrawal)),
                _locked({'toy@q': '1'}, second)))

    def test_the_lean_root_file_keeps_the_imports_of_both_sides(self):
        ours = 'module\n\npublic import LoopGT.Core\npublic import LoopGT.A\n'
        theirs = 'module\n\npublic import LoopGT.Core\npublic import LoopGT.B\n'
        self.assertEqual(
            redelivery.merge_imports(ours, theirs),
            'module\n\npublic import LoopGT.Core\npublic import LoopGT.A\n'
            'public import LoopGT.B\n')
        self.assertEqual(redelivery.merge_imports(ours, ours), ours)


if __name__ == '__main__':
    unittest.main()
