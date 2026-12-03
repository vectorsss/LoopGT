"""The review of a survey: an agent checks and ranks its open questions.

A survey (``survey``) lists the open questions of a domain in
``frontier.md``, the most important first by its own judgement, and nobody
checks that judgement or the questions. Once the survey's commits pass their
checks, and before its new questions are numbered, a Reviewer with the
settings of its role (``LOOPGT_*_REVIEWER``, so preferably another model)
reviews them (``agents/prompts/survey_review.md``).

Blind
=====

The Reviewer runs in a work tree of its own at the commit that the survey
started from (``seal_solutions.fresh_tree``), where the pipeline writes the
survey's file with its questions in the order of their ids (``blind``), and
the register as the survey left it. ``notes/`` and ``runs/`` are not
committed, so they are not there. The Reviewer ranks the questions before it
could know the survey's order; git's history still holds that order, and the
prompt forbids reading it there.

What it decides
===============

For each question, ``keep`` or ``drop``; it may drop only a question that the
register does not hold yet, a new one, and gives the reason. It ranks the
questions it keeps. It writes ``frontier.REVIEW_NAME``, which ends with a
section ``ORDER_HEADING``: one fenced block with a JSON list of one object per
question, ``{"id", "verdict"[, "reason"]}``, the kept ones in its order
(``parse``).

The merge
=========

Without an LLM (``merge``): the dropped questions leave the file, so they are
never numbered. The others are ordered by the sum of their places in the
survey's order and in the review's, ties by the survey's; the questions whose
places lie at least half the list and at least two places apart are named,
for a person to read. The pipeline rewrites ``frontier.md`` in that order
with ``frontier.REVIEWED_LINE``, appends a section ``MERGE_HEADING`` to the
review, and commits both. The survey's register commit then numbers the new
questions in the merged order.

What fails
==========

A review that does not start, fails, commits, changes another file of its
work tree, or writes no review whose order holds each question once, with
reasons for its drops and none of a registered question, is a problem of the
survey: nothing is delivered (``survey``).
"""

import dataclasses
import json
import pathlib
import re

from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.records import frontier
from loopgt.records import questions

ROLE = claim_review.REVIEWER_ROLE
PROMPT = 'agents/prompts/survey_review.md'
ORDER_HEADING = 'Order'
MERGE_HEADING = 'Merged order'
KEEP = 'keep'
DROP = 'drop'

_BLOCK = re.compile(r'^[ \t]*```[a-z]*[ \t]*\n(.*?)^[ \t]*```', re.M | re.S)


@dataclasses.dataclass(frozen=True)
class Review:
    """A survey's review, merged.

    Attributes:
        run_id: The Reviewer's run.
        survey: The ids in the survey's order.
        review: The ids that the review keeps, in its order.
        order: The ids in the merged order, as ``frontier.md`` has them now.
        dropped: Each id that the review dropped, with the reason.
        apart: The ids whose places in the two orders lie far apart.
        commit: The commit of the review and the merged file.
    """
    run_id: str
    survey: tuple[str, ...]
    review: tuple[str, ...]
    order: tuple[str, ...]
    dropped: tuple[tuple[str, str], ...]
    apart: tuple[str, ...]
    commit: str | None


def task(domain: str) -> str:
    """Returns the Reviewer's task for the review of a survey."""
    return '\n\n'.join([
        f'Domain: {domain}. This run reviews a survey, not a result: follow '
        f'{PROMPT} in place of the procedure of your role file. Review the '
        f'open questions in {frontier.path(domain)}.',
        'Nobody is watching this run, so do not ask questions: decide, and '
        f'say in the review what you decided. {pipeline.FOREGROUND}',
        f'Write nothing but {frontier.review_path(domain)}, and keep scripts '
        'and scratch files in your run directory: if anything else in the '
        'work tree changes, the review is not recorded. Commit nothing.',
    ])


def blind(text: str) -> str:
    """Returns a survey's file with its questions in the order of their
    ids."""
    return frontier.reordered(text,
                              sorted(found for _, found in frontier.ids(text)),
                              frontier.FIRST_LINE)


def parse(text: str, listed: list[str],
          registered: set[str]) -> tuple[list[dict], list[str]]:
    """Reads the order of a review.

    Args:
        text: The review.
        listed: The ids of the survey's file.
        registered: The ids that the register held before the survey.

    Returns:
        The entries of its section ``ORDER_HEADING``, in order, and what is
        wrong with them.
    """
    section = claim_review.section(text, ORDER_HEADING)
    block = _BLOCK.search(section + '\n') if section else None
    if block is None:
        return [], [
            f'the review has no section "## {ORDER_HEADING}" with a fenced '
            'block'
        ]
    try:
        entries = json.loads(block.group(1))
    except ValueError as error:
        return [], [f'its order is not JSON: {error}']
    if not isinstance(entries, list) or not all(
            isinstance(entry, dict) and isinstance(entry.get('id'), str)
            for entry in entries):
        return [], ['its order is not a list of objects with an "id"']
    problems = []
    seen = set()
    for entry in entries:
        found = entry['id']
        if found in seen:
            problems.append(f'its order names `{found}` twice')
        seen.add(found)
        if found not in listed:
            problems.append(f'its order names `{found}`, which the survey '
                            'does not list')
        if entry.get('verdict') not in (KEEP, DROP):
            problems.append(f'`{found}` has no verdict "{KEEP}" or "{DROP}"')
        elif entry['verdict'] == DROP:
            if not isinstance(entry.get('reason'), str) or not entry.get(
                    'reason', '').strip():
                problems.append(f'`{found}` is dropped without a reason')
            if found in registered:
                problems.append(f'`{found}` is in the register, so it is not '
                                'dropped')
    problems += [
        f'its order leaves out `{found}`' for found in listed
        if found not in seen
    ]
    return entries, problems


def merge(
    survey: list[str], entries: list[dict]
) -> tuple[list[str], list[tuple[str, str]], list[str], list[str]]:
    """Merges the survey's order with a review's (module docstring).

    Returns:
        The merged order, the dropped ids with their reasons, the review's
        order of the kept ids, and the ids whose places lie far apart.
    """
    dropped = [(entry['id'], entry['reason'].strip())
               for entry in entries
               if entry['verdict'] == DROP]
    gone = {found for found, _ in dropped}
    kept = [found for found in survey if found not in gone]
    ranked = [entry['id'] for entry in entries if entry['verdict'] == KEEP]
    first = {found: place for place, found in enumerate(kept)}
    second = {found: place for place, found in enumerate(ranked)}
    order = sorted(kept,
                   key=lambda found:
                   (first[found] + second[found], first[found]))
    apart = [
        found for found in kept
        if abs(first[found] - second[found]) >= 2 and 2 *
        abs(first[found] - second[found]) >= len(kept)
    ]
    return order, dropped, ranked, apart


def merged_section(survey: list[str], ranked: list[str], order: list[str],
                   dropped: list[tuple[str, str]]) -> str:
    """Renders the section that the pipeline appends to the review."""
    lines = [
        f'## {MERGE_HEADING}', '',
        'Written by the survey pipeline: the order of `frontier.md` is the '
        "sum of each question's places in the survey's order and in this "
        "review's, ties by the survey's.", '',
        '| Question | Survey | Review | Now |', '|---|---|---|---|'
    ]
    lines += [
        f'| `{found}` | {survey.index(found) + 1} | {ranked.index(found) + 1} '
        f'| {place} |' for place, found in enumerate(order, 1)
    ]
    if dropped:
        lines += [
            '', 'Dropped, and not numbered:', '',
            *(f'*   `{found}`: {reason}' for found, reason in dropped)
        ]
    return '\n'.join(lines) + '\n'


def _refusal(tree: pathlib.Path, own: delivery.Repository, start: str,
             record: run_record.RunRecord, given: dict[str, str],
             domain: str) -> str | None:
    """Says why a review run left no review to record, or returns None."""
    name = frontier.review_path(domain)
    if not record.ok:
        return f'ended with status "{record.status}"'
    if own.git('rev-parse', 'HEAD') != start:
        return 'committed in its work tree'
    other = [
        path for path in own.changed_paths()
        if path != name and not (path in given and (tree / path).is_file() and (
            tree / path).read_text(encoding='utf-8') == given[path])
    ]
    if other:
        return 'changed files that are not its review: ' + ', '.join(other)
    if not (tree / name).is_file():
        return f'wrote no {name}'
    return None


def review(context: pipeline.Context, repository: delivery.Repository,
           domain: str, base: str) -> tuple[Review | None, list[str], str]:
    """Has a Reviewer review the survey at HEAD, merges and commits.

    Args:
        context: The survey's context.
        repository: The work tree, at the survey's last commit.
        domain: The domain.
        base: The commit that the survey started from.

    Returns:
        The review, committed, and no problems; or None and its problems,
        with the work tree as it was. Then the Reviewer's run, '' if it did
        not start.

    Raises:
        PipelineError: If the run was voided, or HEAD moved.
    """
    root = context.root
    text = (root / frontier.path(domain)).read_text(encoding='utf-8')
    survey = [found for _, found in frontier.ids(text)]
    given = {frontier.path(domain): blind(text)}
    register = root / questions.path(domain)
    if register.is_file():
        given[questions.path(domain)] = register.read_text(encoding='utf-8')
    run_id, written, problem = _run(context, repository, domain, base, given)
    if problem:
        return None, [problem], run_id
    entries, problems = parse(written, survey, set(questions.load(root,
                                                                  domain)))
    if problems:
        return None, [
            f'the review run {run_id}: {problem}' for problem in problems
        ], run_id
    return _record(context, repository, domain, text, survey, written, run_id,
                   merge(survey, entries)), [], run_id


def _record(context: pipeline.Context, repository: delivery.Repository,
            domain: str, text: str, survey: list[str], written: str,
            run_id: str, merged: tuple) -> Review:
    """Writes the merged file and the review with its merge, and commits
    them (module docstring, "The merge")."""
    order, dropped, ranked, apart = merged
    root = context.root
    (root / frontier.path(domain)).write_text(frontier.reordered(
        text, order, frontier.REVIEWED_LINE),
                                              encoding='utf-8')
    (root / frontier.review_path(domain)).write_text(
        written.rstrip('\n') + '\n\n' +
        merged_section(survey, ranked, order, dropped),
        encoding='utf-8')
    with pipeline.agent_delivery(context, repository) as committer:
        commit = committer.commit(
            f'Order the open questions of {domain} by their review\n\n'
            "The survey pipeline merges the survey's order with its review's "
            'and leaves out the questions that the review dropped.',
            [frontier.path(domain),
             frontier.review_path(domain)])
    return Review(run_id=run_id,
                  survey=tuple(survey),
                  review=tuple(ranked),
                  order=tuple(order),
                  dropped=tuple(dropped),
                  apart=tuple(apart),
                  commit=commit or None)


def _run(context: pipeline.Context, repository: delivery.Repository,
         domain: str, base: str,
         given: dict[str, str]) -> tuple[str, str, str | None]:
    """Runs the Reviewer in a work tree of its own (module docstring, "Blind").

    Args:
        context: The survey's context.
        repository: The work tree, at the survey's last commit.
        domain: The domain.
        base: The commit that the survey started from.
        given: The files that the work tree gets, by path.

    Returns:
        The run, its review and None; or why it left no review to record.

    Raises:
        PipelineError: If the run was voided, or HEAD moved.
    """
    head = (repository.branch(), repository.git('rev-parse', 'HEAD'))
    with seal_solutions.fresh_tree(context.root, repository, base) as tree:
        for path, content in given.items():
            (tree / path).parent.mkdir(parents=True, exist_ok=True)
            (tree / path).write_text(content, encoding='utf-8')
        own = repository.in_tree(tree)
        start = own.git('rev-parse', 'HEAD')
        try:
            record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                       ROLE, task(domain))
        except (backends.BackendError, run_record.RunRefusedError,
                run_record.AgentNotFoundError) as error:
            return '', '', f'the review of the survey did not start: {error}'
        pipeline.keep_run(tree, context.root, record.run_id)
        if record.status == run_record.VOIDED:
            pipeline.require_ok(record)
        if (repository.branch(), repository.git('rev-parse', 'HEAD')) != head:
            raise pipeline.PipelineError(
                f'HEAD moved while the review run {record.run_id} ran; go '
                f'back to {head[0]} at {head[1][:12]}')
        refusal = _refusal(tree, own, start, record, given, domain)
        run_id = record.run_id
        if refusal:
            return run_id, '', f'the review run {run_id} {refusal}'
        return run_id, (tree / frontier.review_path(domain)).read_text(
            encoding='utf-8'), None
