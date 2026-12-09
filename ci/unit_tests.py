"""Runs the unit tests, several test modules at the same time.

Usage:
    python -m ci.unit_tests [--jobs N]

``python -m unittest discover -s tests -t . -p '*_test.py'`` runs the test
modules one after the other in one process. This program runs the same
modules, each in a process of its own and at most N of them at the same
time, and passes if every module passes. A module's tests share nothing
with another module's but the checkout, which no test writes to, so the
order and the number of processes change no result.

The output of a module that fails is printed whole, when the module ends,
so the outputs of two modules never mix. A module that passes gets one
line.

The run cannot end before its slowest module does, so the modules of
``SLOWEST_FIRST`` start first. The list changes how long a run takes and
nothing else; the summary of a run names its slowest modules.
"""

import argparse
from collections.abc import Sequence
import concurrent.futures
import dataclasses
import os
import pathlib
import re
import subprocess
import sys
import time
from typing import TextIO

TESTS = 'tests'
PATTERN = '*_test.py'
# Modules that take much longer than the others, slowest first (module
# docstring).
SLOWEST_FIRST = ('tests.pipelines.paper_test',
                 'tests.pipelines.paper_solve_test')
# How many of the slowest modules the summary names.
_SLOWEST = 5
_RAN = re.compile(r'^Ran (\d+) tests? in ', re.MULTILINE)


@dataclasses.dataclass(frozen=True)
class ModuleRun:
    """The run of one test module.

    Attributes:
        module: The module's dotted name.
        code: The exit code of ``python -m unittest <module>``.
        output: What it printed.
        seconds: How long it took.
    """
    module: str
    code: int
    output: str
    seconds: float

    @property
    def tests(self) -> int:
        """How many tests the module ran, by its own count."""
        found = _RAN.search(self.output)
        return int(found.group(1)) if found else 0


def modules(root: pathlib.Path) -> list[str]:
    """Returns the dotted names of the test modules of a checkout, the files
    ``*_test.py`` below ``tests/``, in the order in which they start: those
    of ``SLOWEST_FIRST``, then the others by name."""
    names = sorted('.'.join(path.relative_to(root).with_suffix('').parts)
                   for path in (root / TESTS).rglob(PATTERN))
    first = [name for name in SLOWEST_FIRST if name in names]
    return first + [name for name in names if name not in first]


def run_module(root: pathlib.Path, module: str) -> ModuleRun:
    """Runs one test module in a process of its own."""
    start = time.monotonic()
    done = subprocess.run([sys.executable, '-m', 'unittest', module],
                          cwd=root,
                          stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,
                          text=True,
                          check=False)
    return ModuleRun(module, done.returncode, done.stdout,
                     time.monotonic() - start)


def run(root: pathlib.Path, jobs: int, out: TextIO) -> int:
    """Runs every test module of a checkout and reports to ``out``.

    Args:
        root: The checkout.
        jobs: How many modules run at the same time.
        out: Where the report goes.

    Returns:
        0 if at least one module ran and every module passed, else 1.
    """
    names = modules(root)
    start = time.monotonic()
    runs = []
    with concurrent.futures.ThreadPoolExecutor(
            max_workers=max(jobs, 1)) as pool:
        futures = [pool.submit(run_module, root, name) for name in names]
        for future in concurrent.futures.as_completed(futures):
            done = future.result()
            runs.append(done)
            if done.code == 0:
                print(
                    f'ok   {done.module}: {done.tests} tests, '
                    f'{done.seconds:.1f} s',
                    file=out,
                    flush=True)
            else:
                print(
                    f'FAIL {done.module}: exit code {done.code}, '
                    f'{done.seconds:.1f} s\n{done.output}',
                    file=out,
                    flush=True)
    return _summary(runs, time.monotonic() - start, out)


def _summary(runs: Sequence[ModuleRun], seconds: float, out: TextIO) -> int:
    """Prints the totals and returns the exit code of ``run``."""
    failed = sorted(done.module for done in runs if done.code != 0)
    slowest = sorted(runs, key=lambda done: -done.seconds)[:_SLOWEST]
    print(
        f'Ran {sum(done.tests for done in runs)} tests of {len(runs)} '
        f'modules in {seconds:.1f} s',
        file=out)
    if slowest:
        print('Slowest modules: ' + ', '.join(
            f'{done.module} ({done.seconds:.1f} s)' for done in slowest),
              file=out)
    if not runs:
        print('FAILED: no test module found', file=out)
        return 1
    if failed:
        print(f'FAILED: {len(failed)} modules: ' + ', '.join(failed), file=out)
        return 1
    print('OK', file=out)
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the tests of the checkout in the working directory."""
    parser = argparse.ArgumentParser(
        description=__doc__.split('\n', maxsplit=1)[0])
    parser.add_argument('--jobs',
                        type=int,
                        default=os.cpu_count() or 1,
                        metavar='N',
                        help='how many test modules run at the same time '
                        '(default: the number of processors)')
    args = parser.parse_args(argv)
    return run(pathlib.Path.cwd(), args.jobs, sys.stdout)


if __name__ == '__main__':
    sys.exit(main())
