"""Reproduce the Q8 experiments and figures, and optionally build the paper."""

import argparse
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
SCRIPTS = (
    'experiments/common_stock/check.py',
    'experiments/common_stock/enumerate_games.py',
    'experiments/network/enumerate_networks.py',
    'experiments/network/chain_figure.py',
    'experiments/spatial/bridge.py',
    'experiments/spatial/stock_paths.py',
    'experiments/spatial/bridge_figure.py',
)


def main() -> None:
    """Run the checked experimental scripts and requested manuscript build."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--paper',
                        action='store_true',
                        help='Compile the LaTeX manuscript after experiments')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit(
            'Run without Python optimization to enable assertions.')
    for script in SCRIPTS:
        print(f'Running {script}', flush=True)
        subprocess.run(
            [sys.executable, '-B', str(HERE / script)], cwd=HERE, check=True)
    print('All experiments and both figures were regenerated.', flush=True)
    if args.paper:
        paper = HERE / 'paper'
        (paper / 'build').mkdir(exist_ok=True)
        command = [
            'pdflatex', '-interaction=nonstopmode', '-halt-on-error',
            '-file-line-error', '-jobname=pollution-networks',
            '-output-directory=build', 'paper.tex'
        ]
        for _ in range(2):
            subprocess.run(command, cwd=paper, check=True)
        print('Built paper/build/pollution-networks.pdf.')


if __name__ == '__main__':
    main()
