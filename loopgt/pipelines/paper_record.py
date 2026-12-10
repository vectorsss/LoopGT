"""The record of a paper that ``auto-paper`` builds (``paper``).

What the command keeps between runs, the state in
``runs/paper/<branch>.json``; how it reads the stages merged into the
paper's branch; the checks of the gate that it runs on that branch; the
report of the paper, which is the description of its pull request; and the
record of the paper that it commits with its model (``build_record``,
``loopgt.records.paper_runs``).
"""

from collections.abc import Callable, Mapping, Sequence
import dataclasses
import datetime
import json
import os
import pathlib
import re
import subprocess
import sys

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import recheck
from loopgt.pipelines import research_outcome
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import paper_runs
from loopgt.records import questions
from loopgt.records import run_files
from loopgt.records import sources
from loopgt.records import statement
from loopgt.records import unit_runs

TRAILER = 'LoopGT-Stage'
# The line of the stage that merges the record of the paper and the index.
INDEX_LINE = 'index'
STATE_DIR = 'paper'
# The checks of ``.github/workflows/gate.yml``, in its order. The last one
# asks that the index match at the pull request's last commit only, so it
# runs at the end alone.
GATE_MODULES = ('protected', 'commit_messages', 'lean_lint', 'review_gate',
                'source_records', 'run_records', 'results_index')
STAGE_MODULES = GATE_MODULES[:-1]
MAINTAINERS = 'ci/maintainers.txt'

# The checks of the gate on the paper's branch: (root, base, head, branch,
# modules) -> one message per failing check.
Gate = Callable[[pathlib.Path, str, str, str, Sequence[str]], list[str]]

_LINE = re.compile(rf'^{re.escape(TRAILER)}[ \t]*:', re.I | re.M)


class Stop(Exception):
    """The paper stops here; the message says why (``paper``)."""


@dataclasses.dataclass
class State:
    """What the command remembers between runs (module docstring).

    Attributes:
        branch: The paper's branch.
        domain: The paper's domain.
        source: The source the Setup was made from.
        questions: The file of the owner's questions for the survey, from
            the root (``paper.PaperOptions``), or None.
        statement: For a paper that starts from a statement
            (``paper_statement``): its ``file``, from the root, the
            ``question`` it asks, by its id, and ``literature``, the run
            that searched its literature, or None before that. None for a
            paper with a source.
        in_progress: The stage that stopped halfway: its ``branch`` and its
            ``stage`` line, or None.
        skipped: The questions whose challenge was not sealed.
        candidates: Each research candidate taken to an end: ``run_id``,
            ``branch``, ``verdicts``, ``grades``, ``statuses``,
            ``no_claim``, ``merged``, ``status`` (after the seal),
            ``negative_example``.
        left: The branches left aside, each with ``branch``, ``why`` and the
            ``unit`` it holds, if one.
        proved: The theorems of the Setup's targets that the audit proved
            after the calibration.
        pushed: The commit of the paper's branch that was pushed last.
        pull_request: The URL of the pull request.
        runs: The agent runs of each stage, by its line.
        solved: Each challenge that ``--auto-solve`` worked on:
            ``question``, ``attempts`` (how many), ``crossing`` (why its
            sides cannot both hold, or ''), ``obstacles`` (the last obstacle
            of each direction with no verified attempt), ``pending`` (the
            best attempts not delivered yet) and ``solutions`` (each
            delivered one: ``claim``, ``side``, ``value``, ``sealed``,
            ``why``), and ``searched``, what its Solvers said they searched
            without success (``loopgt.records.searched``).
        survey_reviews: The review of each merged survey (``survey_review``):
            its ``run``, what it ``dropped`` (id and reason) and the ids
            whose places in the two orders lie ``apart``.
        uncalibrated: Each sealed challenge that ``--auto-solve`` left to
            no Solver, by its question, with why it is not calibrated
            (``seal.uncalibrated``), as the last solve stage found them.
    """
    branch: str
    domain: str
    source: str | None = None
    questions: str | None = None
    statement: dict | None = None
    in_progress: dict | None = None
    skipped: list[str] = dataclasses.field(default_factory=list)
    candidates: list[dict] = dataclasses.field(default_factory=list)
    left: list[dict] = dataclasses.field(default_factory=list)
    proved: list[str] = dataclasses.field(default_factory=list)
    pushed: str | None = None
    pull_request: str | None = None
    runs: dict[str, list[str]] = dataclasses.field(default_factory=dict)
    solved: list[dict] = dataclasses.field(default_factory=list)
    survey_reviews: list[dict] = dataclasses.field(default_factory=list)
    uncalibrated: dict[str, str] = dataclasses.field(default_factory=dict)


def statement_question(state: State) -> str | None:
    """Returns the question of a paper that starts from a statement, by its
    id; None for a paper with a source."""
    return (state.statement or {}).get('question')


def named_source(root: pathlib.Path, state: State) -> str | None:
    """Returns the paper's source as its record and its report name it.

    For a paper of a statement whose question is listed, that is the
    statement that the repository keeps (``statement.path``), which the
    stage that listed the question committed: the copy that the agents
    read lies under ``notes/``, which a reader of the repository does not
    have. The two have the same name and, as the stage wrote them, the
    same text.
    """
    question = statement_question(state)
    if question:
        kept = statement.path(state.domain, question)
        if (root / kept).is_file():
            return kept
    return state.source


def state_path(root: pathlib.Path, branch: str) -> pathlib.Path:
    """Returns the file of a paper's state."""
    return (root / paths.RUNS_DIR / STATE_DIR /
            f'{branch.replace("/", "-")}.json')


def load_state(root: pathlib.Path, branch: str, domain: str) -> State:
    """Reads a paper's state; a new one if there is none.

    Raises:
        PipelineError: If the file cannot be read or is another domain's.
    """
    state = read_state(root, branch)
    if state is None:
        return State(branch, domain)
    if state.domain != domain:
        raise pipeline.PipelineError(
            f'{branch} is the paper of {state.domain}, not of {domain}')
    return state


def read_state(root: pathlib.Path, branch: str) -> State | None:
    """Reads a paper's state; None if it has none.

    Raises:
        PipelineError: If the file cannot be read.
    """
    path = state_path(root, branch)
    if not path.is_file():
        return None
    try:
        return State(**json.loads(path.read_text(encoding='utf-8')))
    except (OSError, ValueError, TypeError) as error:
        raise pipeline.PipelineError(
            f'cannot read {path.relative_to(root)}: {error}') from error


def save_state(root: pathlib.Path, state: State) -> None:
    """Writes a paper's state."""
    path = state_path(root, state.branch)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(dataclasses.asdict(state), indent=2) + '\n',
                    encoding='utf-8')


def enter(repository: delivery.Repository, root: pathlib.Path,
          domain: str) -> State:
    """Finds or opens the paper's branch (``paper``, module docstring).

    Raises:
        PipelineError: If HEAD is somewhere a paper cannot start or go on.
    """
    current = repository.branch()
    if current == delivery.DEFAULT_BRANCH:
        if not repository.is_clean():
            raise delivery.DeliveryError(
                'the work tree has uncommitted changes; commit or stash them '
                'first')
        open_papers = repository.git(
            'branch', '--list', '--no-merged', delivery.DEFAULT_BRANCH,
            '--format=%(refname:short)',
            f'{delivery.PAPER_PREFIX}{delivery.slug(domain)}-*').split()
        if open_papers:
            raise pipeline.PipelineError(
                f'the paper of {domain} on {open_papers[0]} is not merged: '
                f'switch to it to go on (git switch {open_papers[0]}), or '
                'delete it to start again')
        branch = repository.free_name(f'{delivery.PAPER_PREFIX}'
                                      f'{delivery.slug(domain)}-'
                                      f'{delivery.stamp()}')
        repository.git('switch', '-q', '-c', branch)
        state = State(branch, domain)
        save_state(root, state)
        return state
    if current.startswith(delivery.PAPER_PREFIX):
        if not repository.is_clean():
            raise delivery.DeliveryError(
                'the work tree has uncommitted changes; commit or stash them '
                'first')
        return load_state(root, current, domain)
    home = repository.home(current)
    if not home.startswith(delivery.PAPER_PREFIX):
        raise pipeline.PipelineError(
            f'HEAD is on "{current or "a detached commit"}". auto-paper '
            f'starts on {delivery.DEFAULT_BRANCH}, goes on on a '
            f'{delivery.PAPER_PREFIX} branch, and continues a stage on its own '
            'branch')
    state = load_state(root, home, domain)
    found = state.in_progress or {}
    if found.get('branch') != current:
        raise pipeline.PipelineError(
            f'HEAD is on {current}, a branch of the paper {home} on which no '
            f'stage is in progress; switch to {home}')
    return state


def stage_lines(message: str) -> list[str]:
    """Returns what follows the stage lines of a message (``ci.gate``)."""
    return [
        line.split(':', 1)[1].strip()
        for line in message.splitlines()
        if _LINE.match(line)
    ]


def upstream(repository: delivery.Repository) -> str:
    """Returns what a paper's pull request goes into: ``origin/main`` if the
    work tree has it, else ``main``."""
    remote = f'{delivery.REMOTE}/{delivery.DEFAULT_BRANCH}'
    try:
        repository.git('rev-parse', '--verify', '--quiet',
                       f'refs/remotes/{remote}')
    except delivery.DeliveryError:
        return delivery.DEFAULT_BRANCH
    return remote


def merged_stages(repository: delivery.Repository, branch: str) -> list[str]:
    """Lists the stages merged into a paper's branch, oldest first."""
    base = repository.git('merge-base', upstream(repository), branch)
    output = repository.git('log', '--first-parent', '--merges', '--reverse',
                            '--format=%B%x00', f'{base}..{branch}')
    return [
        line for message in output.split('\0') for line in stage_lines(message)
    ]


def maintainer(root: pathlib.Path) -> str | None:
    """Returns the first login of the maintainers' list, or None."""
    path = root / MAINTAINERS
    if not path.is_file():
        return None
    for line in path.read_text(encoding='utf-8').splitlines():
        login = line.split('#', 1)[0].strip()
        if login:
            return login
    return None


def run_gate(root: pathlib.Path, base: str, head: str, branch: str,
             modules: Sequence[str]) -> list[str]:
    """Runs checks of ``gate.yml`` on the paper's branch, as subprocesses.

    They run as the pull request of the first maintainer that
    ``ci/maintainers.txt`` names, the work tree's own code judging. A work
    tree without the gate is not checked.

    Returns:
        One message per check that fails, with its ``FAIL`` lines.
    """
    author = maintainer(root)
    if author is None or not (root / 'ci' / 'gate').is_dir():
        return []
    problems = []
    for name in modules:
        argv = [sys.executable, '-m', f'ci.gate.{name}', '--root', str(root)]
        if name == 'protected':
            argv.append('changed')
        argv += [
            '--base', base, '--head', head, '--branch', branch, '--author',
            author
        ]
        done = subprocess.run(argv,
                              cwd=root,
                              capture_output=True,
                              text=True,
                              check=False)
        if done.returncode == 0:
            continue
        lines = [
            line for line in done.stdout.splitlines()
            if line.startswith(('FAIL', 'error'))
        ]
        problems.append(f'{name}: ' +
                        ('; '.join(lines) or
                         (done.stdout + done.stderr).strip()[-400:]))
    return problems


def open_questions(root: pathlib.Path, domain: str) -> list[str]:
    """Lists a domain's open questions in the order of its ``frontier.md``,
    the most important first (``agents/prompts/survey.md``); a question that
    the file does not list comes after them, by number."""
    register = questions.load(root, domain)
    path = root / frontier.path(domain)
    listed = ([
        question
        for _, question in frontier.ids(path.read_text(encoding='utf-8'))
    ] if path.is_file() else [])
    place = {question: index for index, question in enumerate(listed)}
    return [
        question for question, record in
        sorted(register.items(),
               key=lambda item:
               (place.get(item[0], len(place)), item[1].get('number', 0)))
        if record.get('status') == questions.OPEN
    ]


def unstated_questions(root: pathlib.Path, domain: str) -> frozenset[str]:
    """Returns the questions of a domain that its ``frontier.md`` lists with
    no statement yet (``frontier.unstated``): they get no challenge."""
    path = root / frontier.path(domain)
    if not path.is_file():
        return frozenset()
    return frozenset(frontier.unstated(path.read_text(encoding='utf-8')))


def status(root: pathlib.Path) -> list[str]:
    """Returns what ``python -m loopgt status`` reports: the ledger, the
    source records of draft models, the records of runs with the published
    files of runs, and the records of papers."""
    results, problems = ledger.load_all(root)
    for result in results:
        problems.extend(ledger.validate(root, result))
    problems.extend(
        sources.model_problems(root, [
            name for name in domains.list_names(root)
            if seal.level(root, name) == seal.DRAFT
        ]))
    problems.extend(unit_runs.record_problems(root))
    problems.extend(paper_runs.tree_problems(root))
    return problems


def _specification(root: pathlib.Path, state: State) -> list[str]:
    """The section on whether the specification is right."""
    name = state.domain
    level = seal.level(root, name)
    review = seal.review_file(seal.parse_unit(name))
    line = f'*   Setup: review level `{level}`' + (
        f'; the agent\'s review is `{review}`.' if
        (root / review).is_file() else '.')
    ticked, _ = _checklist(root, name)
    if ticked:
        line += f' {ticked[0].upper()}{ticked[1:]}.'
    elif level == seal.AGENT:
        line += ' No person has compared it with its source.'
    lines = [line]
    if state.proved:
        lines.append(_calibration(root, state))
    listed = (open_questions(root, name) if
              (root / questions.path(name)).is_file() else [])
    unstated = unstated_questions(root, name)
    for question in listed:
        level = seal.level(root, f'{name}@{question}')
        if question in unstated and level == seal.DRAFT:
            lines.append(f'*   Question `{question}`: no challenge, because '
                         'its survey found no statement to prove or refute '
                         'yet.')
            continue
        lines.append(f'*   Question `{question}`: challenge at review level '
                     f'`{level}`' +
                     (' (not sealed; its draft stays on a branch, below)'
                      if question in state.skipped else ''))
    return lines


def _checklist(root: pathlib.Path, name: str) -> tuple[str, bool]:
    """How much of the checklist of the Setup's review, which a person ticks,
    is ticked: a phrase, '' if no box is, and whether every box is."""
    path = f'`{paths.DOMAINS_DIR}/{name}/{ledger.SETUP_REVIEW_NAME}`'
    ticked, total = ledger.setup_review_boxes(root, name)
    if not ticked:
        return '', False
    if ticked == total:
        return f'every item of its checklist {path} is ticked', True
    return (f'{ticked} of the {total} items of its checklist {path} are '
            'ticked', False)


def _calibration(root: pathlib.Path, state: State) -> str:
    """The line of the calibration: the results of the source that the Setup
    states, apart from its other targets, such as its ``nonempty``."""
    kinds = {
        target.theorem: target.kind
        for target in domains.load(root, state.domain).targets
    }
    calibration = [
        theorem for theorem, kind in kinds.items()
        if kind == domains.CALIBRATION
    ]
    proved = [theorem for theorem in calibration if theorem in state.proved]
    line = (f'*   Calibration: {len(proved)} of the {len(calibration)} '
            'results of its source that the Setup states are proved '
            '(`calibration.md`).')
    others = [
        f'`{theorem.rsplit(".", 1)[-1]}` ({kinds.get(theorem) or "a target"})'
        for theorem in state.proved
        if kinds.get(theorem) != domains.CALIBRATION
    ]
    return line + (f' Also proved: {", ".join(others)}.' if others else '')


def _candidate_lines(root: pathlib.Path, entry: dict) -> list[str]:
    """The lines of one research candidate."""
    if entry['no_claim']:
        return [
            f'*   Run `{entry["run_id"]}` found no claim: '
            f'`{entry["no_claim"]}`.'
        ]
    lines = []
    for claim, verdict in entry['verdicts'].items():
        record = research_outcome.read_record(root, claim)
        now = entry.get('status') or entry['statuses'].get(claim)
        lines.append(f'*   `{claim}`: {verdict or "no verdict"}, graded '
                     f'{entry["grades"].get(claim) or "-"}, trust level '
                     f'{record.get("trust_level", "-")}, status `{now}`' +
                     ('' if entry['merged'] else
                      f'; not merged, on `{entry["branch"]}`') +
                     (f'. {entry["why"]}' if entry.get('why') else '') + '.')
        if entry.get('negative_example'):
            lines += [
                '', '    <details><summary>Entry for '
                f'{research_outcome.NEGATIVE_EXAMPLES}</summary>', '',
                *('    ' + line if line else ''
                  for line in entry['negative_example'].splitlines()), '',
                '    </details>'
            ]
    return lines


def _solved_lines(entry: dict) -> list[str]:
    """The lines of one challenge that ``--auto-solve`` worked on."""
    question = entry['question']
    lines = [
        f'*   Solution `{found["claim"]}` of `{question}`: the '
        f'{found["side"]}' + (f' {found["value"]}' if found['value'] else '') +
        (', sealed, status `verified`' if found['sealed'] else
         f', merged but not sealed: {found.get("why") or "-"}') + '.'
        for found in entry['solutions']
    ]
    if entry['crossing']:
        lines.append(f'*   `{question}`: {entry["crossing"]}.')
    lines += [
        f'*   `{question}`, {side}: no verified solution in '
        f'{entry["attempts"]} attempt(s) on the challenge; the last obstacle: '
        f'{obstacle or "not said"}.'
        for side, obstacle in sorted(entry['obstacles'].items())
    ]
    lines += [
        f'*   `{question}`, {found["side"]}: run `{found["run_id"]}` says it '
        f'searched without success (reported, not verified): {found["text"]}'
        for found in entry.get('searched', [])
    ]
    return lines


def _aside_lines(root: pathlib.Path, repository: delivery.Repository,
                 state: State) -> list[str]:
    """The lines of each claim whose round stayed aside before it was a
    candidate, for example because it had problems: its review as its
    branch records it. A stage of a solution or of a candidate's seal that
    stayed aside is not one: it has no review, or its claim is listed."""
    lines = []
    listed = {
        claim for entry in state.candidates for claim in entry['verdicts']
    }
    for entry in state.left:
        unit = entry.get('unit') or ''
        if '@' in unit or ':' not in unit or unit.split(':', 1)[1] in listed:
            continue
        claim = unit.split(':', 1)[1]
        try:
            record = json.loads(
                _text(root, repository, entry['branch'],
                      f'{paths.RESULTS_DIR}/{claim}/{ledger.RECORD_NAME}') or
                '{}')
        except ValueError:
            continue
        if not isinstance(record, dict) or not record.get('review_verdict'):
            continue
        lines.append(
            f'*   `{claim}`: {record["review_verdict"]}, '
            f'graded {record.get("review_significance") or "-"}, trust level '
            f'{record.get("trust_level", "-")}, status '
            f'`{record.get("status")}`; not merged, left aside on '
            f'`{entry["branch"]}` (see "Needs a person").')
    return lines


def _reviews(root: pathlib.Path, state: State) -> list[str]:
    """The reviews that only a person gives: of each unit at the review level
    ``agent``, which a person raises to ``human`` (``docs/review_modes.md``,
    "From ``agent`` to ``human``")."""
    name = state.domain
    needs = []
    if seal.level(root, name) == seal.AGENT:
        ticked, done = _checklist(root, name)
        needs.append(
            '*   The Setup is at review level `agent`: ' +
            (ticked or 'no person has compared it with its source') + '. ' +
            ('' if done else
             'Compare it, definition by definition and target by target, '
             f'using the checklist `{paths.DOMAINS_DIR}/{name}/'
             f'{ledger.SETUP_REVIEW_NAME}` and the agent\'s review '
             f'`{seal.review_file(seal.parse_unit(name))}`. ') +
            'If nothing needs to change, freezing it raises it to `human`; '
            'otherwise it is unsealed and corrected, and what relies on it '
            'is audited again (`docs/review_modes.md`, "From `agent` to '
            '`human`").')
    listed = (open_questions(root, name) if
              (root / questions.path(name)).is_file() else [])
    sealed = [
        question for question in listed
        if seal.level(root, f'{name}@{question}') == seal.AGENT
    ]
    if sealed:
        needs.append(
            '*   Challenges at review level `agent`: ' +
            ', '.join(f'`{question}`' for question in sealed) +
            '. A person raises each to `human` by comparing its two files '
            'with its question and the sources of its baselines, then '
            'freezing them.')
    return needs


def note_survey_review(state: State, review: object) -> None:
    """Notes what the review of a merged survey dropped and where it
    disagreed (``survey_review``)."""
    if review is None:
        return
    state.survey_reviews.append({
        'run': review.run_id,
        'dropped': [list(found) for found in review.dropped],
        'apart': list(review.apart),
    })


def _survey_needs(state: State) -> list[str]:
    """What the review of the paper's last survey left for a person."""
    if not state.survey_reviews:
        return []
    last = state.survey_reviews[-1]
    where = f'`{frontier.review_path(state.domain)}`'
    needs = [
        f'*   The review of the survey dropped `{found}`, which is not '
        f'numbered: {reason} ({where})' for found, reason in last['dropped']
    ]
    if last['apart']:
        needs.append(
            "*   The survey's order and its review's lie far apart on " +
            ', '.join(f'`{found}`' for found in last['apart']) +
            f': read both, and the merged order, in {where}.')
    return needs


def _challenge_needs(root: pathlib.Path, state: State) -> list[str]:
    """The sealed or frozen challenges of the domain that are stale, or not
    calibrated (``seal.uncalibrated``): no solution of them is sealed until
    a person acts."""
    name = state.domain
    needs = []
    for question in challenges.ids(root / paths.DOMAINS_DIR / name):
        unit = f'{name}@{question}'
        if seal.level(root, unit) == seal.DRAFT:
            continue
        stale = seal.stale(root, unit)
        reason = seal.uncalibrated(root, unit)
        if stale:
            needs.append(
                f'*   The challenge `{question}` is stale: '
                f'{"; ".join(stale)}. The owner seals it again on what it '
                'imports now, or lowers what rests on it '
                '(`docs/review_modes.md`).')
        elif reason:
            needs.append(
                f'*   The challenge `{question}` is not calibrated: {reason}. '
                'The owner records its calibration with `attest` '
                '(`docs/review_modes.md`, "What `attest` requires").')
    return needs


def _texts_needed(root: pathlib.Path, domain: str) -> list[str]:
    """The texts that no agent could read in full, where a person puts them,
    and the command that has them read (``recheck``)."""
    try:
        wanting = recheck.wanted(root, domain)
    except (OSError, ValueError, domains.DomainError):
        return []
    files: dict[str, list[str]] = {}
    for item in wanting:
        files.setdefault(item.file,
                         [recheck.citation(item)]).append(f'`{item.unit}`')
    if not files:
        return []
    listed = ''.join(f'\n    *   `{file}`: {found[0]} (for '
                     f'{", ".join(dict.fromkeys(found[1:]))})'
                     for file, found in sorted(files.items()))
    return [
        '*   Texts that no agent could read in full. Put each where it is '
        'listed, or all of them in one folder, and have them read: '
        f'`python -m loopgt recheck {domain} --papers <folder> --deliver pr` '
        f'(`docs/source_records.md`, "Rechecking").{listed}'
    ]


def _needs(root: pathlib.Path, state: State, stopped: str) -> list[str]:
    """The section on what needs a person."""
    needs = (_reviews(root, state) + _challenge_needs(root, state) +
             _survey_needs(state))
    needs += [
        f'*   `{entry["branch"]}`: {entry["why"]}' for entry in state.left
    ]
    needs += _texts_needed(root, state.domain)
    if stopped:
        needs.append('*   Why it stopped:\n\n    ' +
                     stopped.replace('\n', '\n    '))
    return needs or ['Nothing.']


def _text(root: pathlib.Path, repository: delivery.Repository, branch: str,
          name: str) -> str | None:
    """A file on a branch, as a record of a paper keeps it, or None."""
    try:
        text = repository.git('show', f'{branch}:{name}')
    except delivery.DeliveryError:
        return None
    return _kept(root, text)


def _kept(root: pathlib.Path, text: str | None) -> str | None:
    """A text as a record of a paper keeps it (``paper_runs``)."""
    if text is None:
        return None
    return run_files.shorten(run_files.sanitize(text, root, os.environ),
                             paper_runs.MAX_TEXT)


def _source(root: pathlib.Path, source: str | None) -> dict | None:
    """The source of the Setup: a file by its name and digest, or a text."""
    if not source:
        return None
    file = pathlib.Path(source)
    file = file if file.is_absolute() else root / file
    if file.is_file():
        return {
            'name': file.name,
            'sha256': freeze.digest(file),
            'description': None
        }
    return {'name': None, 'sha256': None, 'description': _kept(root, source)}


def _record_runs(root: pathlib.Path, state: State) -> list[dict]:
    """The entries of the runs of every stage and of the runs they started."""
    runs = []
    for line, run_ids in state.runs.items():
        for run_id in unit_runs.with_descendants(root, run_ids):
            record = pipeline.read_record(root, run_id)
            if record:
                runs.append({
                    'stage': line,
                    'entry': unit_runs.entry(record, None)
                })
    return runs


def _record_candidates(root: pathlib.Path, repository: delivery.Repository,
                       state: State) -> list[dict]:
    """Each research candidate; a claim not merged with its text and review."""
    found = []
    for entry in state.candidates:
        claims = []
        for claim, verdict in entry['verdicts'].items():
            kept = not entry['merged']
            directory = f'{paths.RESULTS_DIR}/{claim}'
            claims.append({
                'claim': claim,
                'verdict': verdict,
                'grade': entry['grades'].get(claim),
                'status': entry.get('status') or entry['statuses'].get(claim),
                'claim_text':
                    (_text(root, repository, entry['branch'],
                           f'{directory}/claim.md') if kept else None),
                'review': (_text(root, repository, entry['branch'],
                                 f'{directory}/{seal.CLAIM_REVIEW_FILE}')
                           if kept else None),
                'negative_example': entry.get('negative_example'),
            })
        notes = entry.get('no_claim')
        found.append({
            'run_id': entry['run_id'],
            'branch': entry['branch'],
            'merged': entry['merged'],
            'no_claim': (_kept(root, (root / notes).read_text(
                encoding='utf-8', errors='replace')) if notes and
                         (root / notes).is_file() else notes or None),
            'why': entry.get('why'),
            'claims': claims,
        })
    return found


def _record_aside(root: pathlib.Path, repository: delivery.Repository,
                  state: State) -> list[dict]:
    """Each branch left aside; for a challenge, the review on it."""
    found = []
    for entry in state.left:
        unit = entry.get('unit')
        review = None
        if unit and '@' in unit:
            review = _text(root, repository, entry['branch'],
                           seal.review_file(seal.parse_unit(unit)))
        found.append({
            'branch': entry['branch'],
            'unit': unit,
            'why': _kept(root, entry['why']),
            'review': review
        })
    return found


def build_record(root: pathlib.Path, repository: delivery.Repository,
                 state: State, options: Mapping[str, object]) -> dict:
    """Builds the record of a paper (``loopgt.records.paper_runs``).

    Args:
        root: Repository root.
        repository: The work tree, which holds the paper's branch and the
            branches left aside.
        state: The paper's state.
        options: The options of the command, by ``paper_runs.OPTION_KEYS``.

    Returns:
        The record.
    """
    # Not the stage that merges the record itself: written again, it would
    # never be the same.
    merged = [
        line for line in merged_stages(repository, state.branch)
        if line != INDEX_LINE
    ]
    lines = list(dict.fromkeys([*merged, *state.runs]))
    said = [
        found for entry in state.solved for found in entry.get('searched', [])
    ]
    # A paper whose Solvers searched nothing has no ``searched``, as a record
    # written before it was kept, which then stays as it was.
    return {
        'schema':
            paper_runs.SCHEMA,
        'domain':
            state.domain,
        'branch':
            state.branch,
        'source':
            _source(root, named_source(root, state)),
        'options': {
            key: options.get(key) for key in paper_runs.OPTION_KEYS
        },
        'recorded':
            datetime.datetime.now(datetime.timezone.utc
                                 ).isoformat(timespec='seconds'),
        'stages': [{
            'line': line,
            'merged': line in merged,
            'runs': list(state.runs.get(line, []))
        } for line in lines],
        'runs':
            _record_runs(root, state),
        'calibration': {
            'proved': list(state.proved)
        },
        'candidates':
            _record_candidates(root, repository, state),
        'aside':
            _record_aside(root, repository, state),
        'questions_not_sealed':
            list(state.skipped),
        **({
            'searched': said
        } if said else {}),
    }


@dataclasses.dataclass
class _Cost:
    """What runs cost: their number, the time of the runs a stage started,
    and the tokens of all of them, by the agents' own counters."""
    runs: int = 0
    seconds: float = 0.0
    tokens: dict[str, int] = dataclasses.field(default_factory=dict)

    def add(self, record: Mapping[str, object], own: bool) -> None:
        """Counts a run; its time only if the stage started it, since a run
        that another run started ran within it."""
        self.runs += 1
        if own:
            self.seconds += _seconds(record)
        tokens = record.get('token_usage')
        for name, count in (tokens.items() if isinstance(tokens, dict) else ()):
            if isinstance(count, int) and not isinstance(count, bool):
                self.tokens[name] = self.tokens.get(name, 0) + count

    def row(self, name: str) -> str:
        """The row of a table of costs."""
        tokens = ', '.join(
            f'{counter.removesuffix("_tokens").replace("_", " ")} {count:,}'
            for counter, count in self.tokens.items()) or '-'
        return (f'| {name} | {self.runs} | {_duration(self.seconds)} | '
                f'{tokens} |')


def _seconds(record: Mapping[str, object]) -> float:
    """The time between a run's start and its end, 0 if either is unknown."""
    try:
        started = datetime.datetime.fromisoformat(str(record['started']))
        finished = datetime.datetime.fromisoformat(str(record['finished']))
        return max((finished - started).total_seconds(), 0.0)
    except (KeyError, TypeError, ValueError):
        return 0.0


def _duration(seconds: float) -> str:
    """A time in hours and minutes."""
    minutes = round(seconds / 60)
    if minutes < 60:
        return f'{minutes} min'
    return f'{minutes // 60} h {minutes % 60} min'


def _cost(root: pathlib.Path, state: State) -> list[str]:
    """The section on what the paper cost: per stage, its agent runs and the
    runs they started, from their records in ``runs/``."""
    total = _Cost()
    rows = []
    for line, run_ids in state.runs.items():
        cost = _Cost()
        for run_id in unit_runs.with_descendants(root, run_ids):
            record = pipeline.read_record(root, run_id)
            if record:
                own = run_id in run_ids
                cost.add(record, own)
                total.add(record, own)
        rows.append(cost.row(f'`{line}`'))
    if not rows:
        return ['No agent run.']
    return [
        '| Stage | Runs | Agent time | Tokens |', '|---|---|---|---|', *rows,
        total.row('**All**'), '',
        'Agent time adds up the runs that each stage started; a run that '
        'another run started ran within it, and counts among the runs and '
        'the tokens only. Tokens are summed by the agents\' own counters.'
    ]


def report(root: pathlib.Path,
           repository: delivery.Repository,
           state: State,
           stopped: str = '') -> str:
    """Renders the report of the paper: the pull request's description.

    It is ordered by what the owner judges: whether the specification is
    right, then whether the results matter, then what the machines checked,
    what it cost and what needs a person.
    """
    source = named_source(root, state)
    lines = [
        f'The paper of `{state.domain}`, built by `auto-paper`' +
        (f' from `{source}`' if source else '') + f' on `{state.branch}`.', '',
        (f'**Stopped:** {stopped.splitlines()[0]}'
         if stopped else '**Status:** every stage asked for is done.'), '',
        '## Is the specification right?', '', *_specification(root, state), '',
        '## Do the results matter?', ''
    ]
    lines += [
        line for entry in state.candidates
        for line in _candidate_lines(root, entry)
    ] + _aside_lines(root, repository, state) or ['No research candidate yet.']
    lines += [line for entry in state.solved for line in _solved_lines(entry)]
    lines += [
        f'*   `{question}`: no Solver started, since its challenge is not '
        f'calibrated: {reason}.'
        for question, reason in sorted(state.uncalibrated.items())
    ]
    lines += ['', '## What the machines checked', '']
    lines += [
        f'*   `{TRAILER}: {line}`'
        for line in merged_stages(repository, state.branch)
    ] or ['No stage is merged yet.']
    lines += [
        '', 'The CI gate reads this pull request stage by stage '
        '(`docs/ci.md`, "Stages of a paper").', '', '## What it cost', ''
    ]
    lines += _cost(root, state)
    lines += ['', '## Needs a person', '', *_needs(root, state, stopped)]
    return '\n'.join(lines) + '\n'
