"""What the runs of a write-up are told, and what they write.

The tasks of the three runs of a write-up (``writeup``): the Comparator's
(``compare_task``), the Formal writer's (``write_task``) and the Paper
verifier's (``verify_task``); and the checks of the two files that the
Comparator and the verifier leave in their run's directory,
``selection.json`` (``parse_selection``) and ``verdict.json``
(``parse_verdict``). Each check is of the form alone: nobody reads the
Lean again here, and a verdict is the word of the agent that wrote it.
"""

from collections.abc import Mapping, Sequence
import json
import pathlib
from typing import Any

from loopgt.core import paths
from loopgt.records import ledger
from loopgt.records import writeups

COMPARE_PROMPT = 'agents/prompts/writeup_compare.md'
WRITE_PROMPT = 'agents/prompts/writer.md'
VERIFY_PROMPT = 'agents/prompts/writeup_verify.md'
# What the Comparator and the verifier write in their run's directory.
SELECTION_NAME = 'selection.json'
VERDICT_NAME = 'verdict.json'
ACCEPT = 'accept'
REVISE = 'revise'
VERDICTS = (ACCEPT, REVISE)
# In place of a run, where a person decided.
OPERATOR = 'operator'
_LONGEST_WHY = 1200
_LONGEST_NOTE = 800
_MOST_NOTES = 12


def _line(value: object, longest: int) -> str | None:
    """A non-empty text of at most ``longest`` characters, on one line, or
    None."""
    if not isinstance(value, str) or not value.strip():
        return None
    line = ' '.join(value.split())
    return line if len(line) <= longest else None


def read_json(root: pathlib.Path, run_id: str, name: str) -> object:
    """Returns what a run wrote to a JSON file of its directory, or None."""
    try:
        return json.loads(
            (root / paths.RUNS_DIR / run_id / name).read_text(encoding='utf-8'))
    except (OSError, ValueError, RecursionError):
        return None


def parse_selection(found: object,
                    candidates: Sequence[str]) -> tuple[dict | None, list[str]]:
    """Checks what a Comparator wrote.

    Args:
        found: The content of ``selection.json``.
        candidates: The results that a paper of the domain may cover.

    Returns:
        The selection, its ``title``, ``results`` and ``why``, None if it
        does not pass, and what is wrong with it.
    """
    if not isinstance(found, dict) or set(found) != {'title', 'results', 'why'}:
        return None, [
            f'{SELECTION_NAME} is an object with the keys title, results '
            'and why'
        ]
    wrong = []
    if writeups.title_problem(found['title']):
        wrong.append(str(writeups.title_problem(found['title'])))
    picked = found['results']
    if (not isinstance(picked, list) or not picked or
            not all(isinstance(result, str) for result in picked) or
            len(set(picked)) != len(picked)):
        wrong.append('results is a list of result ids, each once, and at '
                     'least one')
        picked = []
    for result in picked:
        if result not in candidates:
            wrong.append(f'{result}: not a result that a paper of the domain '
                         'may cover')
    why = _line(found['why'], _LONGEST_WHY)
    if why is None:
        wrong.append(f'why is a text of at most {_LONGEST_WHY} characters')
    if wrong:
        return None, wrong
    return {'title': found['title'], 'results': list(picked), 'why': why}, []


def _notes(value: object) -> list[str] | None:
    """The notes of a verdict, each on one line, or None if they are no
    list of texts."""
    if not isinstance(value, list) or len(value) > _MOST_NOTES:
        return None
    notes = [_line(note, _LONGEST_NOTE) for note in value]
    return None if None in notes else [str(note) for note in notes]


def parse_verdict(found: object, results: Sequence[str],
                  keys: Sequence[str]) -> tuple[dict | None, list[str]]:
    """Checks what a verifier wrote.

    ``verdict.json`` holds ``verdict``, ``accept`` or ``revise``;
    ``theorems``, one entry for each result of the paper: its ``result``,
    the verifier's own ``reading`` of the Lean statement, whether the text
    is ``faithful`` to it, and a ``note``; ``citations``, one entry for
    each key that the source cites: its ``key``, whether the record
    ``supports`` what the text says of it, and a ``note``; and ``notes``,
    what a revision has to change. A verdict that accepts has every
    theorem faithful and every citation supported.

    Args:
        found: The content of ``verdict.json``.
        results: The results that the paper covers.
        keys: The keys that the source cites.

    Returns:
        The verdict, its ``verdict`` and ``notes``, the notes of what is
        not faithful or not supported among them, None if the file does
        not pass, and what is wrong with it.
    """
    if not isinstance(found, dict) or set(found) != {
            'verdict', 'theorems', 'citations', 'notes'
    }:
        return None, [
            f'{VERDICT_NAME} is an object with the keys verdict, theorems, '
            'citations and notes'
        ]
    wrong = []
    if found['verdict'] not in VERDICTS:
        wrong.append('verdict is one of ' + ', '.join(VERDICTS))
    notes = _notes(found['notes'])
    if notes is None:
        wrong.append(f'notes is a list of at most {_MOST_NOTES} texts, each '
                     f'of at most {_LONGEST_NOTE} characters')
        notes = []
    faults = []
    for field, name, flag, wanted in (('theorems', 'result', 'faithful',
                                       results), ('citations', 'key',
                                                  'supports', keys)):
        entries = found[field]
        if not isinstance(entries, list) or not all(
                isinstance(entry, dict) and isinstance(entry.get(flag), bool)
                for entry in entries):
            wrong.append(f'{field} is a list of objects, each with {name} '
                         f'and {flag}, true or false')
            continue
        if sorted(str(entry.get(name)) for entry in entries) != sorted(wanted):
            wrong.append(f'{field} has one entry for each of: ' +
                         (', '.join(wanted) or 'nothing'))
            continue
        for entry in entries:
            if field == 'theorems' and _line(entry.get('reading'),
                                             _LONGEST_WHY) is None:
                wrong.append(f'{entry[name]}: reading is your own reading '
                             'of the Lean statement, in a few sentences')
            if not entry[flag]:
                faults.append(f'{entry[name]}: ' + (
                    _line(entry.get('note'), _LONGEST_NOTE) or f'not {flag}'))
    if not wrong and found['verdict'] == ACCEPT and faults:
        wrong.append('a verdict that accepts has every theorem faithful and '
                     'every citation supported')
    if wrong:
        return None, wrong
    return {'verdict': found['verdict'], 'notes': [*faults, *notes]}, []


def _result_lines(root: pathlib.Path, rows: Sequence[writeups.Row]) -> list:
    """What a task says of each result: its id, what it claims, its Lean
    theorem and the files to read."""
    claims = {result.result_id: result for result in ledger.load_all(root)[0]}
    lines = []
    for row in rows:
        lines += [
            f'*   `{row.result}`: {row.heading}',
            f'    *   Claim: {claims[row.result].claim}',
            f'    *   Lean theorem `{row.theorem}`, stated in `{row.file}`; '
            f'trust level {row.trust}, review level {row.review}, status '
            f'{row.status}.',
            f'    *   Its record: `{paths.RESULTS_DIR}/{row.result}/`.'
        ]
    return lines


def compare_rows(root: pathlib.Path, domain: str,
                 update: Mapping[str, Any] | None) -> list[writeups.Row]:
    """The results that a Comparator chooses from: those that a paper of the
    domain may cover, or for a new version of a published paper those of
    its last version that a paper may still cover and the new ones."""
    rows = writeups.candidates(root, domain)
    if not update:
        return rows
    by_id = {row.result: row for row in rows}
    return [
        by_id[result]
        for result in dict.fromkeys([*update['results'], *update['fresh']])
        if result in by_id
    ]


def compare_task(root: pathlib.Path,
                 domain: str,
                 name: str,
                 update: Mapping[str, Any] | None = None) -> str:
    """Returns the task of the Comparator for a paper of a domain, or for
    the new version of a published paper (``update``, the record's)."""
    rows = compare_rows(root, domain, update)
    if not update:
        lines = [
            f'Choose the results of the domain `{domain}` that make one '
            f'paper, the paper `{name}`.', '',
            f'This run compares: follow `{COMPARE_PROMPT}` in place of '
            f'`{WRITE_PROMPT}`. Write no LaTeX, start no other agent and '
            'change no file of this work tree.', '', '## The results that a '
            'paper may cover', '', *_result_lines(root, rows)
        ]
    else:
        listed = [row.result for row in rows]
        published = [result for result in update['results'] if result in listed]
        gone = [result for result in update['results'] if result not in listed]
        lines = [
            f'Choose the results of the new version of the paper `{name}` of '
            f'the domain `{domain}`.', '',
            f'This run compares: follow `{COMPARE_PROMPT}`, and its section '
            f'"A new version of a published paper", in place of '
            f'`{WRITE_PROMPT}`. Write no LaTeX, start no other agent and '
            'change no file of this work tree.', '', '## The published '
            'version', '',
            f'In `{writeups.folder(name)}/`, from commit `{update["commit"]}`: '
            f'"{update["title"]}", with the results ' +
            ', '.join(f'`{result}`' for result in update['results']) + ', in '
            'its order.'
        ]
        if gone:
            lines += [
                '', 'A paper may no longer cover ' +
                ', '.join(f'`{result}`' for result in gone) +
                ': the new version leaves it out.'
            ]
        lines += [
            '', '## The results of the published version that a paper may '
            'still cover', '', *(_result_lines(
                root, [row for row in rows if row.result in published]) or
                                 ['None.']), '',
            '## The results that came since', '', *_result_lines(
                root, [row for row in rows if row.result not in published])
        ]
    lines += [
        '', f'Write your choice to {SELECTION_NAME} in your run directory '
        '(`LOOPGT_RUN_DIR`).'
    ]
    return '\n'.join(lines) + '\n'


def _key_lines(root: pathlib.Path, state: Mapping[str, Any]) -> list[str]:
    """The keys that the paper may cite, each with its record."""
    listed = writeups.records(root, state['domain'], state['results'])
    return [
        f'*   `{key}`: {", ".join(str(a) for a in record["authors"])} '
        f'({record.get("year")}), "{record["title"]}"'
        for key, record in writeups.keyed(listed).items()
    ] or ['The records hold no source: the paper cites nothing.']


def write_task(root: pathlib.Path, state: Mapping[str, Any]) -> str:
    """Returns the task of the Formal writer.

    Args:
        root: The work tree of the run, with the paper's folder as the
            last draft left it.
        state: The record of the write-up.
    """
    top = writeups.folder(state['name'])
    rows, _ = writeups.rows(root, state['domain'], state['results'])
    lines = [
        f'Write the paper `{state["name"]}`: "{state["title"]}".', '',
        f'Its source is in `{top}/{writeups.LATEX_DIR}/`: you write ' +
        ', '.join(f'`{name}`' for name in writeups.WRITTEN) +
        ', and other `.tex` files beside them if you want them. Code has '
        f'written `{writeups.MAIN_NAME}`, the frame that reads them, and '
        f'`{writeups.BIB_NAME}`; it writes both again after your run, and '
        'takes your `.tex` files and nothing else. Commit nothing.', '',
        '## The results that the paper covers, in its '
        'order', '', *_result_lines(root, rows), '',
        '## The keys that the paper may cite', '', *_key_lines(root, state)
    ]
    update = state.get('update')
    if state.get('why'):
        lines += [
            '', '## What the new version changes' if update else
            '## Why these results make one paper', '', state['why']
        ]
    lines += _asked_lines(state)
    drafts = state['drafts']
    if update and not drafts:
        lines += [
            '', '## The published version', '',
            f'The folder holds the paper as published at commit '
            f'`{update["commit"]}`, "{update["title"]}", which covers ' +
            ', '.join(f'`{result}`' for result in update['results']) +
            '. Its files are your last draft: write the new version by '
            'revising them, not anew. Keep what still holds, with its order, '
            'its proofs and its remarks, and change what the results above '
            'ask. A result that the new version does not cover keeps no '
            'theorem and no label of its own: where the text still needs '
            'it, say what implies it.'
        ]
    if drafts:
        last = drafts[-1]
        review = review_of(state, last) or {}
        # What a person asked for has a section of its own.
        said = last['problems'] or ([] if review.get('run_id') == OPERATOR else
                                    review.get('notes', []))
        lines += [
            '', '## The last draft', '',
            'Your files of the last draft are in the folder. ' +
            ('It did not pass the checks that code makes:' if last['problems']
             else 'The verifier asks for a revision:' if said else ''), '',
            *(f'*   {note}' for note in said)
        ]
    return '\n'.join(lines) + '\n'


def _asked_lines(state: Mapping[str, Any]) -> list[str]:
    """What the people who read the paper asked for, as a section of a
    task."""
    asked = [
        note for entry in state.get('asked', ()) for note in entry['notes']
    ]
    if not asked:
        return []
    return [
        '', '## What a person who read the paper asks for', '',
        'It stands above what the verifier says of wording and order, and '
        'never above a Lean statement.', '', *(f'*   {note}' for note in asked)
    ]


def verify_task(root: pathlib.Path, state: Mapping[str, Any],
                keys: Sequence[str]) -> str:
    """Returns the task of the Paper verifier.

    Args:
        root: The work tree of the run: the commit of the draft.
        state: The record of the write-up.
        keys: The keys that the draft cites.
    """
    top = writeups.folder(state['name'])
    rows, _ = writeups.rows(root, state['domain'], state['results'])
    lines = [
        f'Verify the paper `{state["name"]}`, whose source is in '
        f'`{top}/{writeups.LATEX_DIR}/`, theorem by theorem.', '',
        f'This run verifies a paper: follow `{VERIFY_PROMPT}` in place of '
        'the procedure of your role file. There is no claim to review. '
        'Write no review, prove nothing, start no other agent and change no '
        'file of this work tree.', '', '## The results that the paper '
        'covers', '', *_result_lines(root, rows), '',
        '## The keys that the source cites', '',
        *(f'*   `{key}`' for key in keys or ['none']), '',
        f'Their records are in `{top}/{writeups.LATEX_DIR}/'
        f'{writeups.BIB_NAME}`, generated from the `sources.json` of the '
        'domain, of the results and of their challenges.', *_asked_lines(state),
        '', f'Write your verdict to {VERDICT_NAME} in your run directory '
        '(`LOOPGT_RUN_DIR`).'
    ]
    return '\n'.join(lines) + '\n'


def review_of(state: Mapping[str, Any], draft: Mapping[str, Any]):
    """The last review of the source of a draft, or None."""
    for review in reversed(state['reviews']):
        if review.get('digest') == draft.get('digest'):
            return review
    return None
