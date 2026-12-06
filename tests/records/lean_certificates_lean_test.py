"""Certificates checked in Lean, end to end, with real Lean.

A small domain whose Lean files need nothing but Lean and the Core: a lower
bound and a conjecture, each with a certificate module, and a third
challenge whose module accepts everything and does not prove its soundness.
The solutions' proofs are written from their data by ``lean_certificates``,
built with the repository's toolchain by ``lean`` alone, and audited as
usual, as in ``tests/core/audit_check_test.py``. The tests are skipped
where that toolchain is not installed.
"""

import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import solutions
from loopgt.records import lean_certificates

_REPOSITORY = pathlib.Path(__file__).resolve().parents[2]
_TIMEOUT_SECONDS = 600
_HEADER = 'module\n\npublic import {}\n\n@[expose] public section\n\n'
_LINK = 'A. Author, A bound, 2020, Theorem 1, https://example.org/bound'

_SETUP = '''namespace LoopGT.Toy

/-- The sum of a list. -/
def total : List Rat → Rat
  | [] => 0
  | x :: xs => x + total xs

/-- Whether every entry is in `[0, 1]`. -/
def inUnit : List Rat → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && decide (x ≤ 1) && inUnit xs

/-- Lists of at most three entries in `[0, 1]`. -/
def fam : LoopGT.Family := ⟨List Rat, fun xs => inUnit xs = true ∧ xs.length ≤ 3⟩

end LoopGT.Toy
'''

_LOWER = '''namespace LoopGT.Toy.Challenges.{camel}

/-- `c` is above `2`, and some valid list sums to at least `c`. -/
def lower (c : Rat) : Prop :=
  LoopGT.RaisesLowerBound fam (fun _ => True) (fun xs b => b ≤ total xs) c 2

end LoopGT.Toy.Challenges.{camel}
'''

_WORST_CERTIFICATE = '''namespace LoopGT.Toy.Challenges.WorstTotal.Certificate

/-- A list, its length and an offset that `check` ignores. -/
structure Data where
  xs : List Rat
  size : Nat
  offset : Int

/-- Whether `d.xs` is valid and sums to at least `c`, above `2`. -/
def check (c : Rat) (d : Data) : Bool :=
  decide (2 < c) && inUnit d.xs && decide (d.xs.length ≤ 3) && decide (c ≤ total d.xs)

/-- What `check` accepts is a lower bound. -/
theorem check_sound (c : Rat) (d : Data) (h : check c d = true) : lower c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, d.xs, ⟨h2, h3⟩, trivial, h4⟩

end LoopGT.Toy.Challenges.WorstTotal.Certificate
'''

_CONJECTURE = '''namespace LoopGT.Toy.Challenges.TotalAtMostTwo

/-- Every valid list sums to at most `2`. -/
def stmt : Prop := ∀ xs, fam.valid xs → total xs ≤ 2

end LoopGT.Toy.Challenges.TotalAtMostTwo
'''

_REFUTER = 'LoopGT.Toy.Challenges.TotalAtMostTwo.Certificate'
_CONJECTURE_CERTIFICATE = f'namespace {_REFUTER}\n' + '''

/-- A list, entry by entry, each with whether it counts. -/
abbrev Data := List (Rat × Bool)

/-- The entries that count. -/
def entries : Data → List Rat
  | [] => []
  | (x, b) :: rest => if b then x :: entries rest else entries rest

/-- Whether the entries that count are valid and sum to more than `2`. -/
def check (d : Data) : Bool :=
  inUnit (entries d) && decide ((entries d).length ≤ 3) &&
    decide (2 < total (entries d))

/-- What `check` accepts refutes the conjecture. -/
theorem check_sound (d : Data) (h : check d = true) : ¬ stmt := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro hs
  exact absurd h3 (Rat.not_lt.mpr (hs (entries d) ⟨h1, h2⟩))

''' + f'end {_REFUTER}\n'

# A module that accepts everything, and so cannot prove its soundness.
_LAX_CERTIFICATE = '''namespace LoopGT.Toy.Challenges.LaxTotal.Certificate

/-- A list. -/
structure Data where
  xs : List Rat
  size : Nat
  offset : Int

/-- Accepts everything. -/
def check (_c : Rat) (_d : Data) : Bool := true

/-- Not provable. -/
theorem check_sound (c : Rat) (d : Data) (_h : check c d = true) : lower c := by
  sorry

end LoopGT.Toy.Challenges.LaxTotal.Certificate
'''

# Each challenge: its kind, its Lean file, its certificate module, the
# direction it serves and the keys of its objects.
_CHALLENGES = {
    'worst_total': ('bound', _LOWER.format(camel='WorstTotal'),
                    _WORST_CERTIFICATE, 'lower', [['xs', 'size', 'offset']]),
    'total_at_most_two': ('conjecture', _CONJECTURE, _CONJECTURE_CERTIFICATE,
                          'refutation', [['entry', 'counts']]),
    'lax_total': ('bound', _LOWER.format(camel='LaxTotal'), _LAX_CERTIFICATE,
                  'lower', [['xs', 'size', 'offset']]),
}

# Each solution: its challenge, its direction, its value and its data.
_SOLUTIONS = {
    'worst_total_lower_5_over_2': ('worst_total', 'lower', '5/2', {
        'xs': ['1', '1', '1/2'],
        'size': 3,
        'offset': -4
    }),
    'total_at_most_two_refutation': ('total_at_most_two', 'refutation', None, [{
        'entry': '1',
        'counts': True
    }, {
        'entry': '7',
        'counts': False
    }, {
        'entry': '1',
        'counts': True
    }, {
        'entry': '1/3',
        'counts': True
    }]),
    'lax_total_lower_100': ('lax_total', 'lower', '100', {
        'xs': [],
        'size': 0,
        'offset': 0
    }),
    # The list sums to 3, below 7/2: `check` rejects the data.
    'worst_total_lower_7_over_2': ('worst_total', 'lower', '7/2', {
        'xs': ['1', '1', '1'],
        'size': 3,
        'offset': 0
    }),
}
_REJECTED = 'worst_total_lower_7_over_2'


def _toolchain_version() -> str:
    toolchain = (_REPOSITORY / 'lean-toolchain').read_text(encoding='utf-8')
    return toolchain.strip().rsplit(':', 1)[-1].removeprefix('v')


def _run(command: list[str], cwd: pathlib.Path,
         lean_path: pathlib.Path) -> subprocess.CompletedProcess:
    return subprocess.run(command,
                          cwd=cwd,
                          env={
                              **os.environ, 'LEAN_PATH': str(lean_path)
                          },
                          capture_output=True,
                          text=True,
                          timeout=_TIMEOUT_SECONDS,
                          check=False)


def _camel(name: str) -> str:
    return ''.join(part.capitalize() for part in name.split('_'))


def _write(root: pathlib.Path, path: str, text: str) -> None:
    (root / path).parent.mkdir(parents=True, exist_ok=True)
    (root / path).write_text(text, encoding='utf-8')


def _write_domain(root: pathlib.Path) -> list[str]:
    """Writes the domain, its challenges and their certificate modules.

    Returns:
        Their Lean files, from ``lean/``, in the order they build.
    """
    manifest = {
        'name': 'toy',
        'title': 'Toy',
        'lean_module': 'LoopGT.Domains.Toy',
        'result_classes': ['bound'],
        'targets': [],
    }
    _write(root, 'domains/toy/domain.json', json.dumps(manifest))
    (root / 'domains/toy/claims').mkdir(parents=True)
    _write(root, 'lean/LoopGT/Core.lean',
           (_REPOSITORY / 'lean/LoopGT/Core.lean').read_text(encoding='utf-8'))
    _write(root, 'lean/LoopGT/Domains/Toy/Setup.lean',
           _HEADER.format('LoopGT.Core') + _SETUP)
    order = ['LoopGT/Core.lean', 'LoopGT/Domains/Toy/Setup.lean']
    for question, (kind, lean, module, side, objects) in _CHALLENGES.items():
        record: dict = {'question': question, 'kind': kind}
        if kind == 'bound':
            record['lower'] = {
                'predicate': 'RaisesLowerBound',
                'type': 'Rat',
                'baseline': _LINK
            }
        _write(root, f'domains/toy/challenges/{question}.json',
               json.dumps(record))
        _write(
            root, lean_certificates.declaration_file('toy', question),
            json.dumps({
                'challenge': f'toy@{question}',
                'side': side,
                'objects': objects
            }))
        challenge = f'LoopGT/Domains/Toy/Challenges/{_camel(question)}'
        _write(root, f'lean/{challenge}.lean',
               _HEADER.format('LoopGT.Domains.Toy.Setup') + lean)
        _write(root, f'lean/{challenge}/Certificate.lean',
               _HEADER.format(challenge.replace('/', '.')) + module)
        order += [f'{challenge}.lean', f'{challenge}/Certificate.lean']
    _write(root, 'FROZEN', 'domains/toy/domain.json\n')
    freeze.lock(root)
    return order


def _write_solutions(root: pathlib.Path) -> list[str]:
    """Writes each solution as ``new-solution`` and ``certificate-proof``
    would, from its data.

    Returns:
        Their Lean files, from ``lean/``, in the order they build.
    """
    domain = domains.load(root, 'toy')
    order = []
    for claim, (question, side, value, data) in _SOLUTIONS.items():
        solution = solutions.Solution(
            'toy', claim, question, side,
            None if value is None else solutions.parse_value(value))
        for path, text in solutions.files(domain, solution).items():
            _write(root, path, text)
        record = json.loads(lean_certificates.data_text(solution))
        _write(root, lean_certificates.data_file(claim),
               json.dumps({
                   **record, 'data': data
               }))
        lean_certificates.write_proof(root, claim)
        statement = solutions.statement_file(domain, claim)
        order += [
            statement.removeprefix('lean/'),
            lean_certificates.proof_file(domain, claim).removeprefix('lean/')
        ]
    return order


class LeanCertificateTest(unittest.TestCase):
    """Solutions proved by the kernel's evaluation of `check`."""

    results: dict[str, lean_audit.TargetResult] = {}
    rejected = ''
    proofs: dict[str, str] = {}

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp_dir.cleanup)
        root = pathlib.Path(temp_dir.name)
        shutil.copy(_REPOSITORY / 'lean-toolchain', root / 'lean-toolchain')
        build = root / 'build'
        if shutil.which('lean') is None:
            raise unittest.SkipTest('Lean is not installed')
        wanted = _toolchain_version()
        version = _run(['lean', '--version'], root, build)
        if version.returncode != 0 or wanted not in version.stdout:
            raise unittest.SkipTest(f'the toolchain {wanted} is not installed')
        order = _write_domain(root) + _write_solutions(root)
        for name in order:
            olean = (build / name).with_suffix('.olean')
            olean.parent.mkdir(parents=True, exist_ok=True)
            built = _run(
                ['lean', '-R', 'lean', '-o',
                 str(olean), f'lean/{name}'], root, build)
            if f'/{_camel(_REJECTED)}/' in name:
                cls.rejected = built.stdout + built.stderr
                (root / 'domains/toy/claims' / f'{_REJECTED}.json').unlink()
            elif built.returncode != 0:
                raise AssertionError(f'{name} does not build:\n{built.stdout}'
                                     f'{built.stderr}')
        cls.proofs = {
            claim: (root /
                    lean_certificates.proof_file(domains.load(
                        root, 'toy'), claim)).read_text(encoding='utf-8'
                                                       ) for claim in _SOLUTIONS
        }

        def runner(command, cwd):
            if list(command[:2]) == ['lake', 'build']:
                return 0, ''
            assert list(command[:3]) == ['lake', 'env', 'lean']
            done = _run(['lean', *command[3:]], cwd, build)
            return done.returncode, done.stdout + done.stderr

        cls.results = {
            result.theorem.split('.')[-2]: result for result in
            lean_audit.audit(root, domains.load(root, 'toy'), runner=runner)
        }

    def test_a_lower_bound_is_proved_from_the_standard_axioms(self):
        result = self.results['WorstTotalLower5Over2']
        self.assertEqual(result.status, lean_audit.PROVED, result.log)
        self.assertLessEqual(set(result.axioms), lean_audit.STANDARD_AXIOMS)
        self.assertEqual(result.literature_axioms, ())
        proof = self.proofs['worst_total_lower_5_over_2']
        self.assertIn('check_sound (5 / 2)\n', proof)
        self.assertIn(
            '⟨[(1 : Rat), (1 : Rat), (1/2 : Rat)], 3, (-4)⟩\n'
            '    (by decide +kernel)\n', proof)

    def test_a_counterexample_refutes_a_conjecture(self):
        result = self.results['TotalAtMostTwoRefutation']
        self.assertEqual(result.status, lean_audit.PROVED, result.log)
        self.assertLessEqual(set(result.axioms), lean_audit.STANDARD_AXIOMS)

    def test_a_module_that_accepts_everything_proves_nothing(self):
        result = self.results['LaxTotalLower100']
        self.assertEqual(result.status, lean_audit.SORRY, result.log)

    def test_data_that_check_rejects_does_not_build(self):
        self.assertIn('decide', self.rejected)
        self.assertIn('error', self.rejected)


if __name__ == '__main__':
    unittest.main()
