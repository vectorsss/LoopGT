"""Build the Q8 proof and audit it against the published LoopGT statement."""

import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
PROOF = HERE / 'proof'
BASELINE = '897a7b417783816ad5ba3cf63daaea08dbf833ef'
STATEMENT_MODULE = (
    'LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions')
NAMESPACE = 'LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions'


def main() -> None:
    """Compile the local proof and require the upstream audit to check it."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ref',
                        default=BASELINE,
                        help='Git revision used for frozen-file checks')
    args = parser.parse_args()
    subprocess.run(
        [sys.executable, '-m', 'loopgt', 'freeze', 'check', '--ref', args.ref],
        cwd=REPO,
        check=True)
    subprocess.run([
        'lake', 'build', STATEMENT_MODULE,
        'LoopGT.Domains.PollutionShapley.Lemmas.Value'
    ],
                   cwd=REPO,
                   check=True)
    with tempfile.TemporaryDirectory(prefix='q8-audit-',
                                     dir=REPO / '.lake') as directory:
        subprocess.run([
            'lake', 'env', 'lean', '-R',
            str(PROOF), '-o',
            str(pathlib.Path(directory) / 'Proof.olean'),
            str(PROOF / 'Proof.lean')
        ],
                       cwd=REPO,
                       check=True)
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join(
            filter(None, [directory, env.get('LEAN_PATH')]))
        result = subprocess.run([
            'lake', 'env', 'lean', '--run', 'loopgt/core/AuditCheck.lean',
            '--claim', f'{NAMESPACE}.solution', f'{NAMESPACE}.stmt', 'Proof'
        ],
                                cwd=REPO,
                                env=env,
                                text=True,
                                encoding='utf-8',
                                stdout=subprocess.PIPE,
                                check=True)
        print(result.stdout, end='')
        reports = [
            json.loads(line.removeprefix('loopgt-audit: '))
            for line in result.stdout.splitlines()
            if line.startswith('loopgt-audit: ')
        ]
        if len(reports) != 1 or reports[0].get('status') != 'checked':
            raise SystemExit(
                'The upstream checker did not confirm the theorem.')
        report = reports[0]
        if report['statement_module'] != STATEMENT_MODULE:
            raise SystemExit('The statement came from an unexpected module.')
        allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
        if {a['name'] for a in report['axioms']} - allowed_axioms:
            raise SystemExit('The proof depends on additional axioms.')


if __name__ == '__main__':
    main()
