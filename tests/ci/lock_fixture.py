"""Seals for the tests of the gate: digests that read, and published runs.

The core reads ``sealed.lock`` strictly (``loopgt.core.freeze``): a file's
digest is a sha256, and the gate reads the record of a review run from the
copy that the tree publishes (``ci.gate.seal_checks``).
"""

import hashlib
import json
import pathlib

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.records import run_files
from ci.gate import review_gate
from tests import fake_repo

UNIT = 'toy@worst_ratio'
LEAN = 'lean/LoopGT/Domains/Toy'
CLAIM = 'toy:better_bound'
CLAIM_LEAN = f'{LEAN}/Claims/BetterBound.lean'
# A claim's statement that imports the challenge.
IMPORT = ('module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio\n'
          '\ndef Stmt_claim : Prop := True\n')


def digest(text: str) -> str:
    """Returns the sha256 digest of a text."""
    return hashlib.sha256(text.encode()).hexdigest()


def lock(**units: str) -> str:
    """Returns a ``sealed.lock`` whose units hold one file each.

    Args:
        **units: A word of each unit, whose digest its file gets, by the
            unit's name with ``__`` for ``:`` and ``_at_`` for ``@``.
    """
    return json.dumps({
        'attestations': {},
        'schema': 2,
        'units': {
            name.replace('__', ':').replace('_at_', '@'): {
                'files': {
                    'x': digest(word)
                },
                'imports': {}
            } for name, word in units.items()
        }
    }) + '\n'


def publish_runs(root: pathlib.Path) -> list[str]:
    """Publishes the files of every review run of this machine in the
    directory of the unit it reviewed, as a pipeline does with the runs that
    it records (``unit_runs.record_runs``).

    Returns:
        The files written, from the root.
    """
    written = []
    for path in sorted((root / 'runs').glob('*/run.json')):
        try:
            run = json.loads(path.read_text())
        except ValueError:
            continue
        unit = run.get('reviewed_unit') if isinstance(run, dict) else None
        if isinstance(unit, str):
            written += run_files.publish(root,
                                         attestations.unit_home(unit),
                                         path.parent.name,
                                         environ={})
    return written


class GateCase(fake_repo.TestCase):
    """A repository on git, and the gate on what is committed after it.

    Attributes:
        base: The commit that a pull request starts from.
        kept: A commit that a test comes back to (``_keep``).
    """

    def setUp(self):
        super().setUp()
        self.base = ''
        self.kept = ''

    def _head(self) -> str:
        return fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def _commit(self, message: str = 'Change') -> str:
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m', message)
        return self._head()

    def _start(self) -> None:
        """Publishes the runs so far and makes the base."""
        publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.base = self._head()

    def _seal(self, unit: str, publish: bool = True, **kwargs) -> dict:
        """Seals a unit after a review whose run is published, unless
        ``publish`` is False."""
        return seal.seal(self.root,
                         unit,
                         fake_repo.review(self.root, unit,
                                          publish=publish).run_id,
                         runner=fake_repo.lean_from_proved_file,
                         **kwargs)

    def _problems(self, publish: bool = True) -> list[str]:
        """Commits what changed and returns what the gate finds in it."""
        if publish:
            publish_runs(self.root)
        head = self._commit()
        return review_gate.check(self.root, self.base, head).problems

    def _assert_problem(self, problems: list[str], words: str) -> None:
        self.assertTrue(any(words in problem for problem in problems), problems)

    def _keep(self, message: str) -> None:
        """Commits what changed, above the base, to come back to it."""
        publish_runs(self.root)
        self.kept = self._commit(message)

    def _back(self) -> None:
        """Goes back to the commit that ``_keep`` made."""
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.kept)

    def _lock(self) -> freeze.Lock:
        return freeze.read_lock(self.root)

    def _write(self, found: freeze.Lock) -> None:
        freeze.write_lock(self.root, found)


class AttestCase(GateCase):
    """A challenge sealed without its calibration on the base, which a
    claim imports."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        self._seal(UNIT, skip_build=True)
        fake_repo.write_claim(self.root)
        (self.root / CLAIM_LEAN).write_text(IMPORT)
        self._seal(CLAIM)
        self._start()

    def _attest(self, publish: bool = True) -> tuple[str, dict]:
        """Calibrates the challenge and attests it, as the owner's
        ``attest`` does; its review run is published unless ``publish`` is
        False."""
        fake_repo.calibrate(self.root, kind='bound')
        run = fake_repo.review(self.root,
                               UNIT,
                               review_kind='calibration',
                               publish=publish)
        return seal.attest(self.root,
                           UNIT,
                           run.run_id,
                           runner=fake_repo.lean_from_proved_file)

    def _replace(self, key: str, record: dict) -> None:
        """Puts a record into the lock in place of the one of that key."""
        found = self._lock()
        self._write(
            freeze.Lock(found.schema, found.units, {
                **found.attestations, key: record
            }))
