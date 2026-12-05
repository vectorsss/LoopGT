"""The misreadings of a question, listed before its challenge is written.

Before the Modeler's first draft of a challenge, or of its calibration, and
before the first review if the challenge exists already, ``auto-challenge``
(``challenge``) starts a Setup Reviewer run that lists the likely
misreadings of the question (``agents/prompts/misreadings.md``), from the
question and its sources alone.

If the challenge has files, the run works in a fresh work tree of HEAD
without them (``seal_solutions.fresh_tree``): without its JSON and Lean
files, its calibration, the folder ``<question>/``, the calibration's
proofs and the review of its content (``hidden``). The Lean file of the
hypothesis of a reduction stays, since its statement is the question. A
sealed challenge's seal and its records are dropped from that tree's
``sealed.lock`` (``pipeline.drop_seal``), so that the runner finds the
protected files as they are there; the tree goes when the run ends.

The list is kept in the run's directory, ``misreadings.json``, with the
unit, and goes word for word to the Modeler and to every review. The latest
list of a unit that ``runs/`` holds is used again (``last``), so a
challenge's misreadings are listed once.
"""

import dataclasses
import json
import pathlib

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions

# What the run writes in its run's directory, and what the pipeline keeps
# there: the unit and the list.
NAME = 'misreadings.md'
RECORD = 'misreadings.json'


def task(root: pathlib.Path, unit: seal.Unit, question: str,
         assumed: bool) -> str:
    """Returns the task of the run that lists the misreadings.

    Args:
        root: Repository root.
        unit: The challenge.
        question: The question, as the agents read it.
        assumed: Whether the challenge is the hypothesis of a reduction,
            whose statement is the question.
    """
    parts = [
        f'Misreadings of the challenge {unit.name}',
        question,
        'This run is not a review: write no review file. List the likely '
        'misreadings of this question, as `agents/prompts/misreadings.md` '
        f'says, and write them to {NAME} in your run directory '
        '(`LOOPGT_RUN_DIR`).',
    ]
    if assumed:
        lean_file = challenges.lean_file(domains.load(root, unit.domain),
                                         unit.question)
        parts.append(
            f'This question is the statement `stmt` in {lean_file}, as it was '
            'submitted: read that file, and list how a reader could misread '
            'what it says about the Setup.')
    parts.append(pipeline.UNATTENDED)
    return '\n\n'.join(parts)


def hidden(tree: pathlib.Path, unit: seal.Unit,
           keep_statement: bool) -> list[str]:
    """Lists the files of a challenge that its misreading run does not read,
    as a work tree holds them (module docstring).

    Args:
        tree: The work tree.
        unit: The challenge.
        keep_statement: Keep its Lean file, the statement of a hypothesis.
    """
    domain = domains.load(tree, unit.domain)
    statement = challenges.lean_file(domain, unit.question)
    files = [
        tree / name
        for name in (*seal.required_files(tree, unit),
                     *seal.material_files(tree, unit), seal.review_file(unit))
        if not (keep_statement and name == statement)
    ]
    folders = (challenges.calibration_proof_dir(domain, unit.question),
               pathlib.PurePosixPath(
                   challenges.calibration_json(unit.domain,
                                               unit.question)).parent)
    for folder in folders:
        if (tree / folder).is_dir():
            files += (tree / folder).rglob('*')
    return sorted(
        {path.relative_to(tree).as_posix() for path in files if path.is_file()})


def found(root: pathlib.Path, unit: seal.Unit) -> tuple[str, str] | None:
    """Returns the latest list of a challenge's misreadings that ``runs/``
    holds: the name of the directory that keeps it, and the list; None if
    there is none."""
    latest = None
    for path in sorted((root / paths.RUNS_DIR).glob(f'*/{RECORD}')):
        record = pipeline.read_json(path)
        if record.get('unit') == unit.name and isinstance(
                record.get('misreadings'), str):
            latest = (path.parent.name, record['misreadings'])
    return latest


def last(root: pathlib.Path, unit: seal.Unit) -> str | None:
    """Returns the latest list of a challenge's misreadings that ``runs/``
    holds, or None."""
    latest = found(root, unit)
    return latest[1] if latest else None


def make(context: pipeline.Context, unit: seal.Unit, question: str,
         assumed: bool, git_runner: delivery.Runner) -> tuple[str, str]:
    """Runs the misreading pass (module docstring) and keeps its list.

    Args:
        context: The pipeline's context.
        unit: The challenge.
        question: The question, as the agents read it.
        assumed: Whether the challenge is the hypothesis of a reduction.
        git_runner: Runs git, for the fresh work tree.

    Returns:
        The run, and the list.

    Raises:
        PipelineError: If the run failed or was voided.
    """
    root = context.root
    text = task(root, unit, question, assumed)
    if not any((root / name).exists()
               for name in (*seal.required_files(root, unit),
                            *seal.material_files(root, unit))):
        record = pipeline.run_role(context, seal.SETUP_REVIEWER_ROLE, text)
    else:
        repository = delivery.Repository(root, git_runner)
        with seal_solutions.fresh_tree(root, repository) as tree:
            for name in hidden(tree, unit, assumed):
                (tree / name).unlink()
            pipeline.drop_seal(tree, unit.name)
            record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                       seal.SETUP_REVIEWER_ROLE, text)
            pipeline.keep_run(tree, root, record.run_id)
    pipeline.require_ok(record)
    folder = root / paths.RUNS_DIR / record.run_id
    written = folder / NAME
    listed = (written.read_text(
        encoding='utf-8').strip() if written.is_file() else '')
    if not listed:
        context.log(f'{unit.name}: the misreading run listed none')
        listed = 'The misreading run listed none.'
    (folder / RECORD).write_text(
        json.dumps({
            'unit': unit.name,
            'misreadings': listed
        }, indent=2) + '\n',
        encoding='utf-8')
    return record.run_id, listed
