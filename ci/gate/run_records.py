"""Run records: every result and every model says which runs made it.

``loopgt.records.unit_runs`` defines the records, one file per unit:
``results/<id>/runs.json`` and ``domains/<d>/runs.json``. The pipelines write
them from the run records, without an LLM, and ``record-runs`` writes those of
runs started by hand. The ledger (``status``) checks the form of every record.
This check adds what depends on the base of the pull request. For every
author:

1.  The records that the pull request adds or changes are well formed, and a
    record that the base has is not removed while its unit stays.
2.  Entries are only added: every entry of the base stays, in its place, as
    it was. A pull request under the owner's rules (``maintainers``) may fill
    in the model of an entry that has none, with ``model_source`` set to
    ``stated``; nothing else of an entry changes.
3.  A new entry names a backend, its version, a model and an effort, unless
    its unit was already sealed or frozen at the base and the pull request is
    under the owner's rules: there a field that was never recorded stays
    null rather than be guessed, and the check lists it.
4.  Only a pull request under the owner's rules adds an entry whose model
    is ``stated``.
5.  Every run that the ``result.json`` of a result the pull request touches
    names, ``research_run`` and ``review_run``, has an entry in the result's
    record.

Under the strict rules, no agent writes a record:

6.  A result's record changes only in a commit that also changes the
    result's ``review.md``, which is the pipeline's review commit
    (``ci/gate/review_gate.py``). A model's record changes only in the last
    commit of the pull request, which changes nothing but records of runs:
    the pipeline's commit after the agents' commits.

Usage::

    python -m ci.gate.run_records --root <pull request tree> \\
      --base B --head H [--branch x] [--author login] [--summary file]
"""

import argparse
from collections.abc import Sequence
import dataclasses
import json
import pathlib
import sys
from typing import Any

from loopgt.core import domains
from loopgt.core import paths
from loopgt.records import ledger
from loopgt.records import unit_runs
from ci.gate import maintainers
from ci.gate import review_gate
from ci.gate import source_records
from ci.gate import stages
from ci import git

_NAMED_RUNS = ('research_run', 'review_run')


@dataclasses.dataclass
class Report:
    """What the check found."""
    problems: list[str] = dataclasses.field(default_factory=list)
    notes: list[str] = dataclasses.field(default_factory=list)


def unit_of(path: str) -> source_records.Unit | None:
    """Returns the unit whose record of runs a path is, or None."""
    parts = path.split('/')
    if len(parts) != 3 or parts[2] != unit_runs.FILE_NAME:
        return None
    if parts[0] == paths.RESULTS_DIR:
        return source_records.Unit(parts[1], True)
    if parts[0] == paths.DOMAINS_DIR:
        return source_records.Unit(parts[1], False)
    return None


def _entries(root: pathlib.Path, revision: str, path: str) -> list[dict] | None:
    """Reads a record at a revision; None if absent or malformed."""
    content = git.show(root, revision, path)
    if content is None:
        return None
    try:
        return unit_runs.parse(content.decode('utf-8', 'replace'))
    except unit_runs.RunsError:
        return None


def _fills_model(before: dict[str, Any], after: dict[str, Any]) -> bool:
    """Whether an entry changes only by a stated model that it lacked."""
    if before.get('model') is not None or after.get('model') is None:
        return False
    if after.get('model_source') != unit_runs.STATED:
        return False
    rest = {'model', 'model_source'}
    return ({
        k: v for k, v in before.items() if k not in rest
    } == {
        k: v for k, v in after.items() if k not in rest
    })


def _check_growth(path: str, before: Sequence[dict], after: Sequence[dict],
                  strict: bool, report: Report) -> None:
    """Applies rule 2: entries are only added."""
    if len(after) < len(before):
        report.problems.append(
            f'{path}: an entry was removed; a record of runs only grows')
        return
    for old, new in zip(before, after):
        if old == new or (not strict and _fills_model(old, new)):
            continue
        report.problems.append(
            f'{path}: the entry of {old.get("run_id")} changed. Entries are '
            'only added; a maintainer may only fill in a model that is '
            f'missing, as "{unit_runs.STATED}"')


def _check_new(path: str, unit: source_records.Unit, new: Sequence[dict],
               fixed: bool, strict: bool, report: Report) -> None:
    """Applies rules 3 and 4 to the entries a pull request adds."""
    for entry in new:
        name = entry.get('run_id')
        if entry.get('model_source') == unit_runs.STATED and strict:
            report.problems.append(
                f'{path}: {name}: only a maintainer states a model; a '
                'pipeline or record-runs writes the model that the agent '
                f'reported ("{unit_runs.RECORDED}") or that the run asked for '
                f'("{unit_runs.REQUESTED}")')
        empty = unit_runs.missing(entry)
        if not empty:
            continue
        if fixed and not strict:
            report.notes.append(f'{path}: {name} was not recorded with: '
                                f'{", ".join(empty)}')
        else:
            report.problems.append(
                f'{path}: {name} has no {", ".join(empty)}. A new entry names '
                'the backend, its version, the model and the effort; only an '
                f'entry added by a maintainer to {unit}, once it is sealed or '
                'frozen, may leave out what was never recorded')


def _unit_stays(root: pathlib.Path, head: str,
                unit: source_records.Unit) -> bool:
    name = (ledger.RECORD_NAME if unit.is_result else domains.MANIFEST_NAME)
    return git.show(root, head, f'{unit.directory}/{name}') is not None


def _check_record(root: pathlib.Path, base: str, head: str, path: str,
                  strict: bool, report: Report) -> None:
    """Applies rules 1 to 4 to one changed record."""
    unit = unit_of(path)
    content = git.show(root, head, path)
    if content is None:
        if _unit_stays(root, head, unit):
            report.problems.append(f'{path} is removed, but {unit} stays')
        return
    try:
        after = unit_runs.parse(content.decode('utf-8', 'replace'))
    except unit_runs.RunsError as error:
        report.problems.append(f'{path}: {error}')
        return
    found = [f'{path}: {problem}' for problem in unit_runs.problems(after)]
    if found:
        report.problems.extend(found)
        return
    before = _entries(root, base, path) or []
    _check_growth(path, before, after, strict, report)
    _check_new(path, unit, after[len(before):],
               source_records.is_protected_at(root, base, unit), strict, report)


def _check_named(root: pathlib.Path, head: str, result_id: str,
                 report: Report) -> None:
    """Applies rule 5 to one result that the pull request touches."""
    directory = f'{paths.RESULTS_DIR}/{result_id}'
    content = git.show(root, head, f'{directory}/{ledger.RECORD_NAME}')
    try:
        record = json.loads(content or b'')
    except ValueError:
        return  # Absent, or reported by `status`.
    if not isinstance(record, dict):
        return
    named = [
        record[key]
        for key in _NAMED_RUNS
        if isinstance(record.get(key), str) and record[key]
    ]
    if not named:
        return
    file = f'{directory}/{unit_runs.FILE_NAME}'
    entries = _entries(root, head, file)
    if entries is None:
        report.problems.append(
            f'{file} is missing or unreadable, but result.json names the runs '
            f'{", ".join(named)}')
        return
    lacking = [run for run in named if run not in unit_runs.ids(entries)]
    if lacking:
        report.problems.append(
            f'{file} has no entry for {", ".join(lacking)}, which result.json '
            'names')


def _check_strict(root: pathlib.Path, commits: Sequence[str],
                  report: Report) -> None:
    """Applies rule 6: under the strict rules only the pipeline writes."""
    for index, commit in enumerate(commits):
        changed = git.changed_in_commit(root, commit)
        for path in changed:
            unit = unit_of(path)
            if unit is None:
                continue
            if unit.is_result:
                review = f'{unit.directory}/{review_gate.REVIEW_FILE}'
                if review not in changed:
                    report.problems.append(
                        f'{path} changes in commit {commit[:12]}, which is no '
                        'review commit: only the pipeline writes a result\'s '
                        'record of runs, when it records the review')
            elif index != len(commits) - 1 or any(
                    unit_of(other) is None for other in changed):
                report.problems.append(
                    f'{path} changes in commit {commit[:12]}: only the '
                    'pipeline writes a model\'s record of runs, in the last '
                    'commit of the pull request, which changes nothing else')


def check(root: pathlib.Path,
          base: str,
          head: str,
          strict: bool = False) -> Report:
    """Checks the records of runs of a pull request.

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.
        strict: Whether the pull request gets the strict rules.

    Returns:
        The problems, which make the check fail, and notes for the reader.
    """
    report = Report()
    changed = git.changed_between(root, base, head)
    records = [path for path in changed if unit_of(path) is not None]
    for path in records:
        _check_record(root, base, head, path, strict, report)
    claim_lean = review_gate.claim_lean_files(root, (base, head))
    touched = sorted({
        result_id for result_id in (
            review_gate.result_of(path, claim_lean) for path in changed)
        if result_id is not None
    })
    for result_id in touched:
        _check_named(root, head, result_id, report)
    if strict:
        _check_strict(root, git.commits(root, base, head), report)
    if not report.problems and not report.notes:
        report.notes.append(
            'Every changed record of runs is complete.'
            if records else 'This pull request changes no record of runs.')
    return report


def render(report: Report, rules: maintainers.Rules) -> str:
    """Returns the text of a report."""
    lines = [f'Records of runs of a pull request under {rules}.']
    lines.extend(f'note: {note}' for note in report.notes)
    lines.extend(f'FAIL: {problem}' for problem in report.problems)
    lines.append(f'{len(report.problems)} problem(s)' if report.
                 problems else 'records of runs OK')
    return '\n'.join(lines) + '\n'


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.run_records')
    parser.add_argument('--root', default='.', help='pull request tree')
    parser.add_argument('--base', required=True, help='merge base commit')
    parser.add_argument('--head', required=True, help='head commit')
    parser.add_argument('--branch', default='')
    parser.add_argument('--author', default='')
    parser.add_argument('--summary', help='Markdown file to append a report to')
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    text, failed = '', False
    try:
        rules = maintainers.rules(args.branch, args.author, maintainers.load())
        for segment in stages.split(root, args.base, args.head, rules):
            report = check(root, segment.base, segment.head,
                           segment.rules.strict)
            text += segment.heading + render(report, segment.rules)
            failed = failed or bool(report.problems)
    except (git.GitError, maintainers.MaintainersError) as error:
        print(f'error: {error}')
        return 2
    print(text, end='')
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write('## Records of runs\n\n```\n' + text + '```\n')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
