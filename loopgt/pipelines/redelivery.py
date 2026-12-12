"""Redelivery: rebase a branch onto ``main`` and push it again.

Two pull requests of one domain, developed in parallel, can each pass CI
and still collide once the first is merged: the second needs a rebase onto
``main``, and only an audit after the rebase shows whether it still builds.
A rebase rewrites the branch, so the push must be forced, and a pull
request opened by the bot must get its pushes from the bot (``delivery``,
"Who pushes"). ``redeliver`` does all of that in one command:

1.  It refuses to start inside an agent run (a rebase changes protected
    files, which voids the run), while another run is in progress, on a
    work tree with changes, and on a branch that is neither an ``agent/``
    branch nor a paper's (``paper/``). With the bot, it also refuses if the
    branch's open pull request was opened by another identity
    (``delivery.check_author``), and it refuses a paper's branch, whose pull
    request is the owner's. It refuses a paper's branch with a stage in
    progress (``paper_record.State.in_progress``), whose own branch starts at
    the paper's present commit and would not fit the rebased one.
2.  It fetches ``main`` and the branch from ``origin``. A branch that is
    only behind ``origin/<branch>`` is fast-forwarded to it. Otherwise the
    branch must have every commit of ``origin/<branch>``, compared by
    subject, because a rebase changes the commits' ids: a push must not
    drop a round that another machine delivered.
3.  A branch that already contains ``origin/main`` is taken as it is, for
    example after a rebase whose conflicts were resolved by hand.
    Otherwise it is rebased onto ``origin/main``; a conflict aborts the
    rebase, leaves the branch as it was, and stops. A paper's branch is
    rebased with its merge commits, which name its stages
    (``rebase_paper``). There a conflict in one of three files that many
    stages and ``main`` change alike is resolved here: ``sealed.lock`` by
    its units and by the keys of its records (``merge_seals``; a unit or a
    record that both sides change differently stays a conflict, and so does
    a merge that would put two records of one unit and one kind in force),
    the index of the results by regenerating it, and ``lean/LoopGT.lean`` by
    keeping the imports of both sides. Any other conflict stops as above. A
    rebase after which a sealed claim is stale (``seal.stale``) that was not
    before it, and is not stale on ``origin/main`` itself, is undone, and stops:
    what the claim rests on changed on ``main``, and it is sealed again on what
    it rests on now, or its result lowered, first (``docs/review_modes.md``). A
    claim that ``main`` leaves stale, as it does after the owner changes or
    revokes what the claim rests on, is ``main``'s to seal again, and stops no
    branch. A paper's branch whose index of the results is not what the
    ledger generates, because ``main`` brought results without changing the
    index, as the merge of a solution does, gets the index regenerated as a
    stage of its own (``index_stage``), as ``auto-paper`` does at its end.
4.  It checks the frozen files, also against ``origin/main``, and audits
    every domain that the branch changes, or every domain if it changes
    Lean files that belong to none. It stops on the statuses CI fails on
    (``forbidden_axioms``, ``statement_mismatch``, ``build_failed``), and
    on a claim the branch touches whose theorem is not proved, unless its
    status is ``rejected``. CI also compares with ``main``; this does not,
    because that would mean a second build.
5.  It pushes with ``--force-with-lease`` against the commit it fetched in
    step 2, so a push that someone made since then is never overwritten.
    For a paper's branch it records the commit it pushed in the paper's
    state, so that ``auto-paper`` goes on from it rather than taking the
    push for someone else's.

With ``bot`` every git and gh command runs as the bot, the rebase too, so
the rewritten commits name the bot as committer. git's credential helper
and the gh wrapper of the bot environment call this interpreter by its
absolute path, so no ``python`` on the ``PATH`` is needed.
"""

from collections.abc import Iterator, Mapping, Sequence
import collections
import contextlib
import dataclasses
import json
import os
import pathlib

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.records import ledger

UPSTREAM = f'{delivery.REMOTE}/{delivery.DEFAULT_BRANCH}'
# The files whose conflicts a paper's rebase resolves (module docstring).
RESOLVED = (freeze.SEAL_NAME, ledger.INDEX_PATH,
            f'{paths.LEAN_DIR}/LoopGT.lean')
_REJECTED = 'rejected'
# Files outside lean/ whose change can alter any domain's audit.
_LEAN_CONFIGURATION = frozenset(
    {'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'})
_REGISTRY_DIR = 'registry'


@dataclasses.dataclass(frozen=True)
class Redelivered:
    """What ``redeliver`` did.

    Attributes:
        branch: The branch.
        identity: The bot's login if it acted as the bot, else None.
        rebased: Whether it rebased the branch; False if the branch already
            contained ``origin/main``.
        base: The commit of ``origin/main`` that the branch now contains.
        head: The branch's commit after the rebase, which was pushed.
        replaced: The commit of ``origin/<branch>`` that the push replaced,
            or None if the branch was new on ``origin``.
        audits: For each audited domain, the status of each target's
            theorem (the theorem '' stands for a failed build).
        pull_request: The URL of the branch's open pull request, or None.
    """
    branch: str
    identity: str | None
    rebased: bool
    base: str
    head: str
    replaced: str | None
    audits: Mapping[str, Mapping[str, str]]
    pull_request: str | None


def _fetch(repository: delivery.Repository, branch: str) -> str | None:
    """Fetches ``main`` and the branch from ``origin``.

    Returns:
        The commit of the branch on ``origin``, or None if ``origin`` has
        no such branch.
    """
    listed = repository.git('ls-remote', '--heads', delivery.REMOTE,
                            f'refs/heads/{branch}').split()
    refspecs = [delivery.DEFAULT_BRANCH]
    if listed:
        refspecs.append(f'+refs/heads/{branch}:refs/remotes/'
                        f'{delivery.REMOTE}/{branch}')
    repository.git('fetch', '--quiet', delivery.REMOTE, *refspecs)
    if not listed:
        return None
    return repository.git('rev-parse', f'{delivery.REMOTE}/{branch}')


def _subjects(repository: delivery.Repository, tip: str) -> list[str]:
    """Lists the subjects of the commits on ``tip`` that ``main`` lacks."""
    base = repository.git('merge-base', UPSTREAM, tip)
    output = repository.git('log', '--format=%s', f'{base}..{tip}')
    return output.splitlines()


def _catch_up(repository: delivery.Repository, branch: str,
              remote: str | None) -> None:
    """Brings in the commits of ``origin/<branch>`` (step 2).

    Raises:
        delivery.DeliveryError: If the branch has diverged from
            ``origin/<branch>`` and a commit there has no commit with the
            same subject on the branch.
    """
    if remote is None:
        return
    head = repository.git('rev-parse', 'HEAD')
    if head != remote and repository.git('merge-base', head, remote) == head:
        repository.git('merge', '--quiet', '--ff-only', remote)
        return
    missing = collections.Counter(_subjects(
        repository, remote)) - collections.Counter(_subjects(
            repository, 'HEAD'))
    if missing:
        raise delivery.DeliveryError(
            f'{delivery.REMOTE}/{branch} has commits that this branch lacks: ' +
            '; '.join(sorted(missing)) + '. Bring them in first, for example '
            f'with git rebase {delivery.REMOTE}/{branch}, then run redeliver '
            'again')


def _rebase(repository: delivery.Repository) -> bool:
    """Rebases HEAD onto ``origin/main`` unless it contains it already.

    Returns:
        Whether a rebase took place.

    Raises:
        delivery.DeliveryError: If the rebase stops on a conflict. It is
            aborted, so the branch is as before.
    """
    upstream = repository.git('rev-parse', UPSTREAM)
    if repository.git('merge-base', UPSTREAM, 'HEAD') == upstream:
        return False
    if repository.branch().startswith(delivery.PAPER_PREFIX):
        return rebase_paper(repository, fetch=False)
    before = _Before(repository.git('rev-parse', 'HEAD'),
                     stale_claims(repository.root))
    try:
        repository.git('rebase', '--quiet', UPSTREAM)
    except delivery.DeliveryError as error:
        with contextlib.suppress(delivery.DeliveryError):
            repository.git('rebase', '--abort')
        raise delivery.DeliveryError(
            f'the rebase onto {UPSTREAM} stopped, so it was aborted and the '
            f'branch is unchanged. Resolve it by hand (git rebase {UPSTREAM}, '
            'fix the conflicts, git rebase --continue), then run redeliver '
            f'again, which takes the rebased branch as it is.\n{error}'
        ) from error
    _undo_if_stale(repository, before)
    return True


def stale_claims(root: pathlib.Path) -> dict[str, str]:
    """Returns the sealed claims that are stale (``seal.stale``), each with
    its first reason."""
    try:
        units = freeze.read_seals(root)
    except ValueError as error:
        return {freeze.SEAL_NAME: str(error)}
    found = {}
    for name in sorted(units):
        if ':' not in name or '@' in name:
            continue
        reasons = seal.stale(root, name)
        if reasons:
            found[name] = reasons[0]
    return found


@dataclasses.dataclass(frozen=True)
class _Before:
    """The branch before its rebase.

    Attributes:
        head: Its commit.
        stale: Its sealed claims that were stale already
            (``stale_claims``).
    """
    head: str
    stale: Mapping[str, str]


def stale_upstream(repository: delivery.Repository) -> dict[str, str]:
    """Returns the sealed claims that are stale on ``origin/main`` itself
    (``stale_claims``), read in a fresh work tree of it; none if git cannot
    make one, so that a doubt undoes the rebase."""
    try:
        with seal_solutions.fresh_tree(repository.root, repository,
                                       UPSTREAM) as tree:
            return stale_claims(tree)
    except delivery.DeliveryError:
        return {}


def _undo_if_stale(repository: delivery.Repository, before: _Before) -> None:
    """Undoes a rebase after which a sealed claim is stale that was not
    before it, and is not on ``origin/main`` itself (module docstring, step
    3).

    Raises:
        delivery.DeliveryError: If one is; the branch is at its commit from
            before the rebase again.
    """
    stale = {
        name: reason
        for name, reason in stale_claims(repository.root).items()
        if name not in before.stale
    }
    if stale:
        upstream = stale_upstream(repository)
        stale = {
            name: reason
            for name, reason in stale.items()
            if name not in upstream
        }
    if not stale:
        return
    repository.git('reset', '--quiet', '--hard', before.head)
    raise delivery.DeliveryError(
        f'after the rebase onto {UPSTREAM} these sealed claims would be '
        f'stale, and are not on {UPSTREAM}, so it was undone and the branch is '
        'unchanged: ' +
        '; '.join(f'{name}: {reason}' for name, reason in stale.items()) +
        f'. What they rest on changed on {delivery.DEFAULT_BRANCH}: seal them '
        'again on what they rest on now, or lower their results, first '
        '(docs/review_modes.md)')


def _merge(before: dict, ours: dict, after: dict) -> dict | None:
    """Merges three versions of a section of ``sealed.lock`` by key.

    Returns:
        Ours with every key that theirs changed, added or removed; None if
        ours changed one of those keys otherwise.
    """
    merged = dict(ours)
    for name in set(before) | set(after):
        if before.get(name) == after.get(name):
            continue  # Theirs left it as it was.
        if merged.get(name) not in (before.get(name), after.get(name)):
            return None
        if name in after:
            merged[name] = after[name]
        else:
            merged.pop(name, None)
    return merged


def _doubled(found: freeze.Lock, root: pathlib.Path | None) -> bool:
    """Whether two records of one unit and one kind are in force.

    With the work tree, a record is in force as ``freeze.record_in_force``
    says; without it, if no ``revoke`` names it and its unit is sealed with
    its content.
    """
    withdrawn = freeze.revoked(found)
    counted = collections.Counter()
    for name, record in found.attestations.items():
        if record.get('kind') == freeze.REVOKE:
            continue
        if root is not None:
            holds = freeze.record_in_force(root, found, name, record)
        else:
            entry = found.units.get(str(record.get('unit'))) or {}
            holds = (name not in withdrawn and
                     entry.get('files') == record.get('content'))
        if holds:
            counted[(record.get('unit'), record.get('kind'))] += 1
    return any(count > 1 for count in counted.values())


def merge_seals(base: str,
                ours: str,
                theirs: str,
                root: pathlib.Path | None = None) -> str | None:
    """Merges three versions of ``sealed.lock``: its units by unit, its
    records by key.

    Args:
        base: The text of the common ancestor, '' if it had none.
        ours: The text on the side being rebased onto.
        theirs: The text of the commit being replayed.
        root: The work tree, whose files tell which records are in force;
            without it, a record counts if no ``revoke`` names it and its
            unit is sealed with its content.

    Returns:
        The merged text, as ``freeze.write_lock`` writes it; None if a unit
        or a record changed differently on both sides, two records of one
        unit and one kind would be in force, or a text cannot be read
        (``freeze.parse_lock``).
    """
    empty = freeze.Lock(freeze.SCHEMA, {}, {})
    try:
        locks = [
            freeze.parse_lock(text) if text.strip() else empty
            for text in (base, ours, theirs)
        ]
    except ValueError:
        return None
    units = _merge(*(found.units for found in locks))
    records = _merge(*(found.attestations for found in locks))
    if units is None or records is None:
        return None
    if _doubled(freeze.Lock(freeze.SCHEMA, units, records), root):
        return None
    return json.dumps(
        {
            'attestations': records,
            'schema': freeze.SCHEMA,
            'units': units
        },
        indent=2,
        sort_keys=True) + '\n'


def merge_imports(ours: str, theirs: str) -> str:
    """Merges two versions of ``lean/LoopGT.lean``: ours, then the imports
    that only theirs has."""
    lines = ours.rstrip('\n').split('\n')
    lines += [
        line for line in theirs.rstrip('\n').split('\n')
        if line.strip().startswith(('import ',
                                    'public import ')) and line not in lines
    ]
    return '\n'.join(lines) + '\n'


def _version(repository: delivery.Repository, stage: int, path: str) -> str:
    """Returns one side of a conflicted file, '' if that side lacks it."""
    try:
        return repository.git('show', f':{stage}:{path}') + '\n'
    except delivery.DeliveryError:
        return ''


def _resolve(repository: delivery.Repository, files: Sequence[str]) -> str:
    """Resolves the conflicts of a paper's rebase that it can (module
    docstring, step 3).

    Returns:
        '' if every file is resolved, else why not.
    """
    other = sorted(set(files) - set(RESOLVED))
    if other:
        return f'conflicts in {", ".join(other)}'
    root = repository.root
    for path in sorted(files, key=lambda name: name == ledger.INDEX_PATH):
        if path == freeze.SEAL_NAME:
            text = merge_seals(
                *(_version(repository, stage, path) for stage in (1, 2, 3)),
                root=root)
            if text is None:
                return (f'{path} changes one unit or one record on both '
                        'sides, or would hold two records of one unit and '
                        'one kind in force')
        elif path == ledger.INDEX_PATH:
            (root / path).write_text('', encoding='utf-8')
            ledger.update_index(root)
            text = (root / path).read_text(encoding='utf-8')
        else:
            text = merge_imports(_version(repository, 2, path),
                                 _version(repository, 3, path))
        (root / path).write_text(text, encoding='utf-8')
        repository.git('add', '--', path)
    return ''


def rebase_paper(repository: delivery.Repository,
                 log: pipeline.Log = pipeline.log_to_stderr,
                 fetch: bool = True) -> bool:
    """Rebases a paper's branch, at HEAD, onto ``origin/main``.

    The rebase keeps the merge commits, which name the stages, and resolves
    the conflicts that it can (module docstring, step 3).

    Args:
        repository: The work tree, on the paper's branch.
        log: Receives a line per resolved conflict.
        fetch: Fetch ``main`` from ``origin`` first.

    Returns:
        Whether a rebase took place: False if the branch contains
        ``origin/main`` already.

    Raises:
        delivery.DeliveryError: If the rebase stops on a conflict that it
            cannot resolve, or a sealed claim is stale after it. It is
            aborted or undone, so the branch is as before.
    """
    if fetch:
        repository.git('fetch', '--quiet', delivery.REMOTE,
                       delivery.DEFAULT_BRANCH)
    upstream = repository.git('rev-parse', UPSTREAM)
    if repository.git('merge-base', UPSTREAM, 'HEAD') == upstream:
        return False
    before = _Before(repository.git('rev-parse', 'HEAD'),
                     stale_claims(repository.root))
    try:
        repository.git('rebase', '--quiet', '--rebase-merges', UPSTREAM)
    except delivery.DeliveryError as error:
        _go_on(repository, str(error), log)
    _undo_if_stale(repository, before)
    return True


def index_stage(repository: delivery.Repository) -> bool:
    """Regenerates the index of the results of a paper's branch, at HEAD, as
    a stage of its own, if it is not what the ledger generates (module
    docstring, step 3).

    Returns:
        Whether a stage was merged.
    """
    root = repository.root
    if not ledger.index_diff(root):
        return False
    paper = repository.branch()
    side = repository.free_name(
        f'{delivery.SEAL_PREFIX}index-{delivery.stamp()}')
    repository.switch_new(side)
    ledger.update_index(root)
    repository.commit(
        'Regenerate the index of the results\n\nThe results that main '
        'brought are not in it.', [ledger.INDEX_PATH])
    repository.git('switch', '-q', paper)
    repository.git('merge', '--quiet', '--no-ff', '-m',
                   'Merge the index of the results', '-m',
                   f'{paper_record.TRAILER}: {paper_record.INDEX_LINE}', side)
    repository.git('branch', '-q', '-D', side)
    return True


def _go_on(repository: delivery.Repository, stopped: str,
           log: pipeline.Log) -> None:
    """Resolves the conflicts of a paper's rebase that stopped, until it
    ends (module docstring, step 3).

    Raises:
        delivery.DeliveryError: If a conflict cannot be resolved. The
            rebase is aborted.
    """
    while True:
        files = repository.git('diff', '--name-only',
                               '--diff-filter=U').splitlines()
        why = _resolve(repository, files) if files else stopped
        if why:
            with contextlib.suppress(delivery.DeliveryError):
                repository.git('rebase', '--abort')
            raise delivery.DeliveryError(
                f'the rebase onto {UPSTREAM} stopped ({why}), so it was '
                'aborted and the branch is unchanged. Resolve it by hand '
                f'(git rebase --rebase-merges {UPSTREAM}, fix the conflicts, '
                'git rebase --continue), then run again')
        log(f'resolved {", ".join(files)}')
        try:
            repository.git('-c', 'core.editor=true', 'rebase', '--continue')
            return
        except delivery.DeliveryError as error:
            stopped = str(error)


def _record(root: pathlib.Path, result_id: str) -> dict:
    """Returns a result's ``result.json``, or {} if it cannot be read."""
    try:
        record = json.loads((root / paths.RESULTS_DIR / result_id /
                             ledger.RECORD_NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}
    return record if isinstance(record, dict) else {}


def touched(root: pathlib.Path, changed: Sequence[str],
            names: Sequence[str]) -> tuple[list[str], set[str]]:
    """Finds the domains and claims that changed files belong to.

    Args:
        root: Repository root, at the branch's head.
        changed: The files the branch changes, relative to the root.
        names: The domains of the repository.

    Returns:
        The domains to audit, sorted: every domain if a Lean file, the Lean
        configuration or the axiom registry changed outside any one
        domain; and the claim units, ``<domain>:<claim>``, whose claim file
        or result the branch changes.
    """
    loaded = {name: domains.load(root, name) for name in names}
    found: set[str] = set()
    units: set[str] = set()
    everything = False
    for path in changed:
        parts = path.split('/')
        if parts[0] == paths.DOMAINS_DIR and len(parts) > 2:
            if parts[1] in loaded:
                found.add(parts[1])
                if (len(parts) == 4 and parts[2] == domains.CLAIMS_DIR and
                        parts[3].endswith('.json')):
                    units.add(f'{parts[1]}:{parts[3][:-len(".json")]}')
        elif parts[0] == paths.RESULTS_DIR and len(parts) > 2:
            domain = _record(root, parts[1]).get('domain')
            if domain in loaded:
                found.add(domain)
                units.add(f'{domain}:{parts[1]}')
        elif parts[0] in (paths.LEAN_DIR,
                          _REGISTRY_DIR) or (path in _LEAN_CONFIGURATION):
            owner = [
                name for name, domain in loaded.items()
                if path == f'{domain.lean_dir}.lean' or
                path.startswith(f'{domain.lean_dir}/')
            ]
            found.update(owner)
            everything = everything or not owner
    return sorted(loaded if everything else found), units


def _audit(root: pathlib.Path, names: Sequence[str], units: set[str],
           build_runner: lean_audit.Runner) -> tuple[dict, list[str]]:
    """Audits the domains and judges the result (module docstring, step 4).

    Returns:
        The statuses by theorem, by domain, and one message per problem.
    """
    audits: dict[str, dict[str, str]] = {}
    problems = []
    for name in names:
        domain = domains.load(root, name)
        try:
            results = lean_audit.audit(root, domain, runner=build_runner)
        except (lean_audit.FrozenFilesChangedError,
                lean_audit.LeanNotFoundError) as error:
            raise pipeline.PipelineError(
                f'the audit of {name} did not run: {error}') from error
        audits[name] = {result.theorem: result.status for result in results}
        for result in results:
            if result.status not in (lean_audit.PROVED, lean_audit.SORRY):
                problems.append(f'{name}: {result.theorem or "(build)"}: '
                                f'{result.status}')
        for target in domain.targets:
            if target.unit not in units:
                continue
            status = audits[name].get(target.theorem, 'not audited')
            claim = target.unit.split(':', 1)[1]
            if (status != lean_audit.PROVED and
                    _record(root, claim).get('status') != _REJECTED):
                problems.append(f'{name}: the claim {claim} is not proved: '
                                f'{target.theorem} is {status}')
    return audits, problems


@contextlib.contextmanager
def _acting(root: pathlib.Path, environ: Mapping[str, str], bot: bool,
            repository: delivery.Repository) -> Iterator[delivery.Repository]:
    if bot:
        with pipeline.as_bot(root, environ, repository) as as_bot:
            yield as_bot
    else:
        yield repository


def _require_startable(root: pathlib.Path, environ: Mapping[str, str],
                       repository: delivery.Repository,
                       branch: str | None) -> str:
    """Checks step 1 of the module docstring and switches to the branch.

    Returns:
        The branch.
    """
    if environ.get(run_record.RUN_DIR_ENV):
        raise pipeline.PipelineError(
            f'{run_record.RUN_DIR_ENV} is set, so this is an agent run. A '
            'rebase changes protected files, which voids the run: run '
            'redeliver outside any agent run')
    pipeline.require_idle(root)
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them first')
    if branch and branch != repository.branch():
        repository.git('switch', '-q', branch)
    current = repository.branch()
    if not current.startswith((delivery.AGENT_PREFIX, delivery.PAPER_PREFIX)):
        raise delivery.DeliveryError(
            f'"{current or "a detached HEAD"}" is not an '
            f'{delivery.AGENT_PREFIX} branch; redeliver takes agent branches '
            f'and the branches of papers ({delivery.PAPER_PREFIX}) only')
    return current


def _check(root: pathlib.Path, repository: delivery.Repository, rebased: bool,
           build_runner: lean_audit.Runner,
           log: pipeline.Log) -> dict[str, dict[str, str]]:
    """Checks the frozen files and audits the branch (step 4).

    Returns:
        The statuses by theorem, by audited domain.

    Raises:
        PipelineError: If a check fails or the audit does not run.
    """
    branch = repository.branch()
    problems = freeze.check(root) + freeze.check_against_ref(root, UPSTREAM)
    if problems:
        raise pipeline.PipelineError(
            'the frozen files fail their checks, so nothing was pushed:\n  ' +
            '\n  '.join(problems))
    changed = repository.git('diff', '--name-only', '--no-renames', UPSTREAM,
                             'HEAD').splitlines()
    names, units = touched(root, changed, domains.list_names(root))
    log(f'{branch}: auditing ' + (', '.join(names) or 'no domain'))
    audits, problems = _audit(root, names, units, build_runner)
    if problems:
        undo = (f' (the branch stays rebased here; git reset --hard '
                f'{delivery.REMOTE}/{branch} undoes that)' if rebased else '')
        raise pipeline.PipelineError(
            f'the audit fails, so nothing was pushed{undo}:\n  ' +
            '\n  '.join(problems))
    return audits


def _push(repository: delivery.Repository, remote: str | None,
          identity: str | None, log: pipeline.Log) -> str:
    """Pushes HEAD with a lease on ``remote`` (step 5) and returns HEAD."""
    branch = repository.branch()
    head = repository.git('rev-parse', 'HEAD')
    if head == remote:
        log(f'{branch}: {delivery.REMOTE} already has {head[:12]}')
        return head
    repository.git('push', '--quiet', '-u',
                   f'--force-with-lease={branch}:{remote or ""}',
                   delivery.REMOTE, branch)
    log(f'{branch}: pushed {head[:12]}' +
        (f' as {identity}' if identity else ''))
    return head


def _check_paper(root: pathlib.Path, branch: str) -> None:
    """Refuses a paper's branch with a stage in progress (step 1)."""
    state = (paper_record.read_state(root, branch)
             if branch.startswith(delivery.PAPER_PREFIX) else None)
    if state is not None and state.in_progress:
        raise delivery.DeliveryError(
            f'{branch} has a stage in progress on '
            f'{state.in_progress.get("branch")}, which starts at the paper\'s '
            'present commit: finish it with auto-paper first, then redeliver')


def _note_push(root: pathlib.Path, branch: str, head: str) -> None:
    """Records the commit pushed in a paper's state (step 5)."""
    state = (paper_record.read_state(root, branch)
             if branch.startswith(delivery.PAPER_PREFIX) else None)
    if state is not None:
        state.pushed = head
        paper_record.save_state(root, state)


def redeliver(root: pathlib.Path,
              branch: str | None = None,
              bot: bool = False,
              environ: Mapping[str, str] | None = None,
              build_runner: lean_audit.Runner = lean_audit.run_subprocess,
              git_runner: delivery.Runner = delivery.run_subprocess,
              log: pipeline.Log = pipeline.log_to_stderr) -> Redelivered:
    """Rebases a branch onto ``main``, audits it and pushes it.

    Args:
        root: Repository root.
        branch: The branch to redeliver; switched to first. Defaults to the
            current branch.
        bot: Act as the bot: rebase, push and look up the pull request with
            the bot's identity.
        environ: The owner's environment. Defaults to ``os.environ``.
        build_runner: Replaces Lean in tests.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.

    Returns:
        What was done.

    Raises:
        PipelineError: If this is an agent run or another run is in
            progress, the frozen files fail their checks, the audit
            fails or does not run, or a paper's state cannot be read.
            After a rebase, the branch stays rebased locally and nothing is
            pushed.
        delivery.DeliveryError: If the work tree is not clean, the branch is
            neither an agent branch nor a paper's (with the bot, not a
            paper's), is a paper's with a stage in progress, lacks commits
            of ``origin/<branch>``, the
            rebase stops on a conflict, the pull request was opened by
            another identity, or a git or gh command fails, the push
            included.
        run_record.RunRefusedError: If ``bot`` is set and the bot is not set up.
    """
    environ = os.environ if environ is None else environ
    branch = _require_startable(root, environ,
                                delivery.Repository(root, git_runner), branch)
    if bot and branch.startswith(delivery.PAPER_PREFIX):
        raise delivery.DeliveryError(
            f'{branch} is the branch of a paper, whose pull request is the '
            'owner\'s: redeliver it without --bot')
    _check_paper(root, branch)
    identity = runner.load_bot(root, environ).login if bot else None
    with _acting(root, environ, bot,
                 delivery.Repository(root, git_runner)) as repository:
        pull_request = repository.find_pull_request(branch)
        delivery.check_author(pull_request, identity)
        remote = _fetch(repository, branch)
        _catch_up(repository, branch, remote)
        rebased = _rebase(repository)
        log(f'{branch}: ' + (f'rebased onto {UPSTREAM}'
                             if rebased else f'already contains {UPSTREAM}'))
        if branch.startswith(delivery.PAPER_PREFIX) and index_stage(repository):
            log(f'{branch}: regenerated the index of the results, as a stage')
        audits = _check(root, repository, rebased, build_runner, log)
        head = _push(repository, remote, identity, log)
        base = repository.git('rev-parse', UPSTREAM)
    _note_push(root, branch, head)
    return Redelivered(
        branch=branch,
        identity=identity,
        rebased=rebased,
        base=base,
        head=head,
        replaced=remote,
        audits=audits,
        pull_request=str(pull_request.get('url')) if pull_request else None)
