"""The runs that made a result or a model, as their pages show them.

The rows come from the unit's record of runs, ``runs.json`` (``unit_runs``),
as it is in the commit that the site is built from: the record grows after a
seal. A field that the record leaves null reads "not recorded". A model that
the agent did not report is marked: ``requested`` if the run asked for it,
``stated`` if the owner filled it in afterwards. What of the operator's own
configuration was not kept out is listed as the record lists it.
"""

import datetime
from typing import Any

from loopgt.records import run_files
from loopgt.records import unit_runs
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import wording


def _missing() -> markup.Html:
    return el('span', wording.RUN_NOT_RECORDED, class_='aside')


def _value(value: Any) -> object:
    return _missing() if value is None else value


def _role(entry: dict, files: markup.Html | None) -> markup.Html:
    role = wording.RUN_ROLES.get(entry['role'], entry['role'])
    if entry.get('round') is not None:
        role = wording.run_round(role, entry['round'])
    return el('span', role, el('br'), el('code',
                                         entry['run_id'],
                                         class_='small'),
              el('br') if files else None, files)


def _files(entry: dict, unit_dir: str, published: dict[str, tuple[str, ...]],
           commit: str) -> markup.Html | None:
    """Links the published files of a run (``run_files``), or None."""
    names = published.get(entry['run_id'], ())
    links = [
        el('a',
           wording.RUN_FILES[name],
           href=wording.file_url(
               commit, run_files.path(unit_dir, entry['run_id'], name)))
        for name in run_files.NAMES
        if name in names
    ]
    return el('span', markup.join(*links, sep=' · '),
              class_='small') if links else None


def _agent(entry: dict) -> markup.Html:
    version = entry.get('backend_version')
    return el('span', entry.get('backend'), ' ',
              version if version is not None else _missing())


def _model(entry: dict) -> object:
    if entry.get('model') is None:
        return _missing()
    marks = {
        unit_runs.STATED: (wording.STATED, 'amber', wording.STATED_NOTE),
        unit_runs.REQUESTED:
            (wording.REQUESTED, 'grey', wording.REQUESTED_NOTE),
    }
    mark = marks.get(entry.get('model_source'))
    if mark is None:
        return el('code', entry['model'])
    label, colour, note = mark
    return el('span',
              el('code', entry['model']),
              ' ',
              layout.badge(label, colour),
              title=note)


def _configuration(entry: dict) -> object:
    loaded = entry.get('user_config_not_kept_out')
    if loaded is None:
        return _missing()
    return wording.not_kept_out(
        [wording.USER_CONFIG.get(item, item) for item in loaded])


def _minutes(entry: dict) -> str | None:
    try:
        started, finished = (datetime.datetime.fromisoformat(entry[key])
                             for key in ('started', 'finished'))
    except (TypeError, ValueError):
        return None
    return wording.minutes(round((finished - started).total_seconds() / 60))


def _time(entry: dict) -> object:
    if entry.get('started') is None:
        return _missing()
    took = _minutes(entry)
    return el('span', layout.time(entry['started'], minutes=True),
              el('br') if took else None, took)


def _tokens(entry: dict) -> object:
    tokens = entry.get('tokens')
    if not tokens:
        return _missing()
    return el(
        'span',
        ', '.join(
            wording.counter(name, count) for name, count in tokens.items()),
        class_='small')


def section(entries: tuple[dict, ...],
            note: str,
            unit_dir: str = '',
            published: tuple[tuple[str, tuple[str, ...]], ...] = (),
            commit: str = '') -> markup.Html | None:
    """Returns the section of the runs, or None if there is no record.

    Args:
        entries: The entries of the unit's record of runs.
        note: What the section says first.
        unit_dir: The unit's directory, from the root.
        published: The published files of each run, by run.
        commit: The commit at which the files are linked.
    """
    if not entries:
        return None
    files = dict(published)
    rows = [
        el(
            'tr',
            el('th',
               _role(entry, _files(entry, unit_dir, files, commit)),
               scope='row'), el('td', _agent(entry)), el('td', _model(entry)),
            el('td', _value(entry.get('effort'))),
            el('td', _configuration(entry)), el('td', _time(entry)),
            el('td', _tokens(entry)), el('td', _value(entry.get('outcome'))))
        for entry in entries
    ]
    return layout.section(wording.RUNS,
                          el('p', note, class_='note'),
                          layout.table(wording.RUN_COLUMNS, rows),
                          anchor='runs')
