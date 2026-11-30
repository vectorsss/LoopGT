"""Repository layout: where the core expects to find things."""

import os
import pathlib

ROOT_ENV = 'LOOPGT_ROOT'
ROOT_MARKER = 'FROZEN'

DOMAINS_DIR = 'domains'
LEAN_DIR = 'lean'
LEAN_AUDIT_DIR = 'lean/Audit'
RESULTS_DIR = 'results'
RUNS_DIR = 'runs'
AXIOM_REGISTRY = 'registry/literature_axioms.json'


def find_root(start: pathlib.Path | None = None) -> pathlib.Path:
    """Finds the repository root.

    The root is ``$LOOPGT_ROOT`` when that variable is set, otherwise the
    closest ancestor of ``start`` that contains the ``FROZEN`` list.

    Args:
        start: Directory to search from. Defaults to the working directory.

    Returns:
        The absolute path of the repository root.

    Raises:
        FileNotFoundError: If no ancestor of ``start`` contains ``FROZEN``.
    """
    env_root = os.environ.get(ROOT_ENV)
    if env_root:
        return pathlib.Path(env_root).resolve()
    here = (start or pathlib.Path.cwd()).resolve()
    for candidate in (here, *here.parents):
        if (candidate / ROOT_MARKER).is_file():
            return candidate
    raise FileNotFoundError(
        f'No {ROOT_MARKER} file in {here} or its parents. Run from inside '
        f'the repository or set {ROOT_ENV}.')
