"""The record of a paper that ``auto-paper`` built, kept with its model.

A paper's pull request leaves on ``main`` what was merged, and its
description says the rest: what stayed aside and why, what it cost. The
description is not in the repository, and the branches left aside are not
pushed. So ``auto-paper`` writes, at the end of a paper, one record per
paper's branch, ``domains/<d>/paper_runs/<name>.json``, named after the
branch ``paper/<name>`` (``path``), whose name has the domain's underscores
as hyphens, and merges it with the index (``paper``)::

    {
      "schema": 1,
      "domain": "<d>",
      "branch": "paper/<name>",
      "source": {"name": "<file name>", "sha256": "<hex>", "description": null},
      "options": {"until": "research", "candidates": 1, ...},
      "recorded": "2026-12-02T10:00:00+00:00",
      "stages": [{"line": "setup <d>", "merged": true, "runs": ["<run id>"]}],
      "runs": [{"stage": "setup <d>", "entry": {<an entry of runs.json>}}],
      "calibration": {"proved": ["<theorem>"]},
      "candidates": [
        {"run_id": "<run id>", "branch": "agent/...", "merged": false,
         "no_claim": null, "why": "<why it is not merged>",
         "claims": [{"claim": "<id>", "verdict": "APPROVE", "grade": "KNOWN",
                     "status": "candidate", "claim_text": "<claim.md>",
                     "review": "<review.md>",
                     "negative_example": "<entry>"}]}
      ],
      "aside": [{"branch": "seal/...", "unit": "<d>@<question>",
                 "why": "<why>", "review": "<the review on that branch>"}],
      "questions_not_sealed": ["<question>"],
      "searched": [{"challenge": "<d>@<question>", "side": "upper",
                    "run_id": "<run id>", "text": "<what was searched>"}]
    }

*   ``source``: the file the Setup was made from, by its name and digest,
    never its path; or the description it was made from.
*   ``stages``: every stage line that ran, whether it was merged, and its
    agent runs; ``runs``: the entry of each of these runs and of the runs
    they started (``unit_runs.entry``), so that a paper's cost is in one
    place, also for the stages that stayed aside.
*   ``candidates``: each research candidate taken to an end. A claim that
    was not merged keeps its ``claim.md`` and its last ``review.md``, read
    from its branch: what the paper tried and why it was not kept.
*   ``aside``: each branch left aside, with the unit it holds and the review
    on it.
*   ``searched``: what the Solvers of ``--auto-solve`` said they searched
    without success, reported and not verified
    (``loopgt.records.searched``). A record without any, or written before
    ``auto-paper`` kept them, has no such key.

Texts are at most ``MAX_TEXT`` bytes each, and pass ``run_files.sanitize``.
The gate accepts the record only from a pipeline: in the ``index`` stage of
a paper, or under the owner's rules (``ci/gate/run_records.py``), and
``status`` checks its form (``tree_problems``).
"""

from collections.abc import Mapping
import json
import pathlib
import re
from typing import Any

from loopgt.core import paths
from loopgt.records import run_files
from loopgt.records import searched
from loopgt.records import unit_runs

DIR_NAME = 'paper_runs'
SCHEMA = 1
BRANCH_PREFIX = 'paper/'
MAX_TEXT = 64 * 1024
KEYS = ('schema', 'domain', 'branch', 'source', 'options', 'recorded', 'stages',
        'runs', 'calibration', 'candidates', 'aside', 'questions_not_sealed',
        'searched')
# The keys that auto-paper wrote later: a record from before has none.
_LATER_KEYS = ('searched',)
# What the paper's last run was asked: not how it delivered, which changes
# nothing of the paper.
OPTION_KEYS = ('until', 'candidates', 'challenges', 'allow_open_calibration',
               'checkers', 'max_rounds', 'bot', 'auto_solve', 'solvers',
               'solve_rounds', 'survey', 'planning', 'advisor', 'orchestrator')
# The options that auto-paper took later, group by group in the order it took
# them: a record from before a group has none of its keys, nor of the later
# groups'.
_LATER_OPTION_KEYS = (('auto_solve', 'solvers', 'solve_rounds'), ('survey',),
                      ('planning',), ('advisor',), ('orchestrator',))
_SOURCE_KEYS = ('name', 'sha256', 'description')
_STAGE_KEYS = ('line', 'merged', 'runs')
_CANDIDATE_KEYS = ('run_id', 'branch', 'merged', 'no_claim', 'why', 'claims')
_CLAIM_KEYS = ('claim', 'verdict', 'grade', 'status', 'claim_text', 'review',
               'negative_example')
_ASIDE_KEYS = ('branch', 'unit', 'why', 'review')
_NAME = re.compile(r'[a-z][a-z0-9_]{0,63}')
_STAMPED = re.compile(r'[A-Za-z0-9._-]{1,120}')
_TIME = re.compile(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}'
                   r'(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})')
_DIGEST = re.compile(r'[0-9a-f]{64}')


def path(domain: str, branch: str) -> str:
    """Returns the record of a paper's branch, from the root."""
    return (f'{paths.DOMAINS_DIR}/{domain}/{DIR_NAME}/'
            f'{branch.removeprefix(BRANCH_PREFIX)}.json')


def is_record(found: str) -> bool:
    """Whether a path, from the root, is a record of a paper."""
    parts = found.split('/')
    return (len(parts) == 4 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == DIR_NAME and parts[3].endswith('.json'))


def dump(record: Mapping[str, Any]) -> str:
    """Returns the text of a record, in the order of ``KEYS``."""
    return json.dumps(
        {
            key: record.get(key)
            for key in KEYS
            if key in record or key not in _LATER_KEYS
        },
        indent=2,
        ensure_ascii=False) + '\n'


def same(first: Mapping[str, Any], second: Mapping[str, Any]) -> bool:
    """Whether two records say the same, whenever they were recorded."""
    return ({
        k: v for k, v in first.items() if k != 'recorded'
    } == {
        k: v for k, v in second.items() if k != 'recorded'
    })


def load(file: pathlib.Path) -> dict:
    """Reads a record; {} if it is missing or not a JSON object."""
    try:
        record = json.loads(file.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}
    return record if isinstance(record, dict) else {}


def _is_text(value: Any) -> bool:
    return value is None or (isinstance(value, str) and
                             len(value.encode('utf-8')) <= MAX_TEXT)


def _shape(value: Any, keys: tuple[str, ...], where: str) -> list[str]:
    if not isinstance(value, dict) or set(value) != set(keys):
        return [f'{where} must be an object with exactly the keys {list(keys)}']
    return []


def _option_problems(options: Any) -> list[str]:
    """The options take every key, or every key but those of the later groups
    from one group on."""
    keys = set(OPTION_KEYS)
    for group in reversed(_LATER_OPTION_KEYS):
        keys -= set(group)
        if isinstance(options, dict) and set(options) == keys:
            return []
    return _shape(options, OPTION_KEYS, 'options')


def _strings(value: Any) -> bool:
    return isinstance(value, list) and all(isinstance(v, str) for v in value)


def _source_problems(source: Any) -> list[str]:
    if source is None:
        return []
    wrong = _shape(source, _SOURCE_KEYS, 'source')
    if wrong:
        return wrong
    if source['sha256'] is not None and not (isinstance(
            source['sha256'], str) and _DIGEST.fullmatch(source['sha256'])):
        wrong.append('source.sha256 must be 64 hexadecimal digits or null')
    if source['name'] is not None and (not isinstance(source['name'], str) or
                                       '/' in source['name'] or
                                       '\\' in source['name']):
        wrong.append('source.name is a file name, not a path')
    if not _is_text(source['description']):
        wrong.append(f'source.description is longer than {MAX_TEXT} bytes')
    return wrong


def _stage_problems(record: Mapping[str, Any]) -> list[str]:
    wrong = []
    stages = record['stages']
    if not isinstance(stages, list):
        return ['stages must be a list']
    for index, stage in enumerate(stages):
        found = _shape(stage, _STAGE_KEYS, f'stages[{index}]')
        if not found and not (isinstance(stage['line'], str) and isinstance(
                stage['merged'], bool) and _strings(stage['runs'])):
            found = [
                f'stages[{index}]: line is a string, merged a boolean '
                'and runs a list of run ids'
            ]
        wrong += found
    runs = record['runs']
    if not isinstance(runs, list):
        return wrong + ['runs must be a list']
    for index, run in enumerate(runs):
        found = _shape(run, ('stage', 'entry'), f'runs[{index}]')
        if not found:
            found = [
                f'runs[{index}].entry: {problem}'
                for problem in unit_runs.entry_problems(run['entry'])
            ]
        wrong += found
    return wrong


def _candidate_problems(record: Mapping[str, Any]) -> list[str]:
    candidates = record['candidates']
    if not isinstance(candidates, list):
        return ['candidates must be a list']
    wrong = []
    for index, entry in enumerate(candidates):
        where = f'candidates[{index}]'
        found = _shape(entry, _CANDIDATE_KEYS, where)
        if found:
            wrong += found
            continue
        if not isinstance(entry['claims'], list):
            wrong.append(f'{where}.claims must be a list')
            continue
        for number, claim in enumerate(entry['claims']):
            found = _shape(claim, _CLAIM_KEYS, f'{where}.claims[{number}]')
            if not found and not all(
                    _is_text(claim[key]) for key in _CLAIM_KEYS):
                found = [
                    f'{where}.claims[{number}]: every value is a string of at '
                    f'most {MAX_TEXT} bytes, or null'
                ]
            wrong += found
    return wrong


def _keys_problems(record: Any) -> list[str]:
    """The record has every key, or every key but the later ones."""
    if isinstance(record, dict) and set(record) == set(KEYS) - set(_LATER_KEYS):
        return []
    return _shape(record, KEYS, 'the record')


def _searched_problems(found: Any) -> list[str]:
    """Checks what Solvers said they searched (``searched``)."""
    if not isinstance(found, list) or not all(
            isinstance(entry, dict) for entry in found):
        return ['searched must be a list of objects']
    return [f'searched: {problem}' for problem in searched.problems(found)]


def problems(record: Any, found: str = '') -> list[str]:
    """Checks the form of a record (module docstring).

    Args:
        record: The record, as read from JSON.
        found: Its path from the root, to check that the path fits it; ''
            not to check.

    Returns:
        One message per problem.
    """
    wrong = _keys_problems(record)
    if wrong:
        return wrong
    if record['schema'] != SCHEMA:
        return [f'schema {record["schema"]!r}: this version reads {SCHEMA}']
    domain, branch = record['domain'], record['branch']
    if not (isinstance(domain, str) and _NAME.fullmatch(domain)):
        wrong.append('domain must be the name of a domain')
    if not (isinstance(branch, str) and branch.startswith(BRANCH_PREFIX) and
            _STAMPED.fullmatch(branch.removeprefix(BRANCH_PREFIX))):
        wrong.append(f'branch must be a branch "{BRANCH_PREFIX}<name>"')
    elif found and isinstance(domain, str) and found != path(domain, branch):
        wrong.append(f'a record of {branch} is {path(domain, branch)}')
    if not (isinstance(record['recorded'], str) and
            _TIME.fullmatch(record['recorded'])):
        wrong.append('recorded must be a time in ISO 8601')
    wrong += _source_problems(record['source'])
    wrong += _option_problems(record['options'])
    wrong += _stage_problems(record)
    calibration = record['calibration']
    if (_shape(calibration, ('proved',), 'calibration') or
            not _strings(calibration['proved'])):
        wrong.append('calibration must be {"proved": [<theorem>, ...]}')
    wrong += _candidate_problems(record)
    aside = record['aside']
    if not isinstance(aside, list):
        wrong.append('aside must be a list')
    else:
        for index, entry in enumerate(aside):
            found_shape = _shape(entry, _ASIDE_KEYS, f'aside[{index}]')
            if not found_shape and not all(
                    _is_text(entry[key]) for key in _ASIDE_KEYS):
                found_shape = [
                    f'aside[{index}]: every value is a string of at most '
                    f'{MAX_TEXT} bytes, or null'
                ]
            wrong += found_shape
    if not _strings(record['questions_not_sealed']):
        wrong.append('questions_not_sealed must be a list of questions')
    wrong += _searched_problems(record.get('searched', []))
    text = dump(record)
    wrong += [
        problem.replace('<record>: ', '')
        for problem in run_files.text_problems('<record>', text)
    ]
    return wrong


def tree_problems(root: pathlib.Path) -> list[str]:
    """Checks every record of a paper in the tree."""
    found = []
    for file in sorted((root / paths.DOMAINS_DIR).glob(f'*/{DIR_NAME}/*')):
        name = file.relative_to(root).as_posix()
        if not is_record(name) or not file.is_file():
            found.append(f'{name}: {paths.DOMAINS_DIR}/<d>/{DIR_NAME}/ holds '
                         'only records of papers, <branch name>.json')
            continue
        try:
            record = json.loads(file.read_text(encoding='utf-8'))
        except (OSError, ValueError) as error:
            found.append(f'{name}: not JSON: {error}')
            continue
        found += [f'{name}: {problem}' for problem in problems(record, name)]
    return found
