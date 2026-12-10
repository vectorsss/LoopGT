"""Delivery: how a pipeline hands its work to the owner.

A pipeline changes files. Delivery turns the changes into something the
owner can review on GitHub, in steps that each include the previous one:

    none     leave everything where it is (default)
    commit   commit on a branch of its own, never on ``main``
    push     also push the branch to ``origin``
    pr       also open a pull request against ``main``, or, if one is
             already open for the branch, let the push update it

Who makes the commits depends on the pipeline. ``auto-setup`` commits
itself, because the shape of a Setup pull request is fixed: the revision,
then the seal. In ``auto-research`` and ``calibrate`` the agents commit as
``AGENTS.md`` requires, because only they know where one step ends, except
that ``auto-research`` commits the review of a round itself
(``claim_review``). Those two pipelines always work on an ``agent/`` branch,
and delivery only pushes.

Who pushes
==========

By default the launcher pushes and opens pull requests as the owner, with
the owner's own git and gh. With ``--bot``, ``auto-research`` and
``calibrate`` push the agents' work and open its pull request as the bot
instead, and ``auto-research`` commits the review as the bot: they hand
delivery a ``Repository`` whose commands run in a bot environment
(``pipeline.agent_delivery``). A pull request then has one
author and one pusher, the bot, so the owner can approve it, as long as
every later round of it is delivered as the bot too; ``check_author``
refuses a round whose identity differs from the pull request's author.
Delivery that changes protected paths, the seal of ``auto-setup`` and
``seal-claim``, always runs as the owner.

Home branches
=============

A pipeline starts on a *home* branch and works on a branch of its own that
leaves it: ``main``, or the branch of a paper, ``paper/<domain>-<stamp>``,
which ``auto-paper`` builds stage by stage (``paper``). A branch that a
pipeline creates records its home in the git configuration of the work
tree, ``branch.<branch>.loopgt-home``, so that a later run on it, which
continues a round, finds where the round's work starts. A branch without
that record has ``main`` as its home.

Everything here runs ``git`` and ``gh`` (the GitHub CLI) through a runner,
so tests can replace them. ``gh`` must be logged in for ``pr``.
"""

from collections.abc import Callable, Mapping, Sequence
import dataclasses
import datetime
import json
import pathlib
import subprocess

NONE = 'none'
COMMIT = 'commit'
PUSH = 'push'
PR = 'pr'
# What becomes of a pull request that a pipeline opens: the policy of the
# default branch decides, or it carries the label that keeps it for a
# person (ci/gate/merge.py).
MERGE_AUTO = 'auto'
MERGE_WAIT = 'wait'
MERGES = (MERGE_AUTO, MERGE_WAIT)
HOLD_LABEL = 'hold'
LEVELS = (NONE, COMMIT, PUSH, PR)  # Each includes the previous ones.

DEFAULT_BRANCH = 'main'
AGENT_PREFIX = 'agent/'
SEAL_PREFIX = 'seal/'
PAPER_PREFIX = 'paper/'
REMOTE = 'origin'
# The git configuration key that records a branch's home (module docstring).
HOME_KEY = 'loopgt-home'

# A runner executes argv in a directory, with an environment or None for
# the launcher's own, and returns (exit code, output).
Runner = Callable[[Sequence[str], pathlib.Path, Mapping[str, str] | None],
                  tuple[int, str]]


class DeliveryError(RuntimeError):
    """A git or gh command failed, or the branch is not fit for delivery."""


def run_subprocess(argv: Sequence[str],
                   cwd: pathlib.Path,
                   env: Mapping[str, str] | None = None) -> tuple[int, str]:
    """Default runner: executes argv and captures its output.

    Args:
        argv: Program and arguments.
        cwd: Working directory.
        env: The complete environment, or None for the launcher's own.

    Returns:
        The exit code and the combined standard output and error.

    Raises:
        DeliveryError: If the program is not installed.
    """
    try:
        completed = subprocess.run(argv,
                                   cwd=cwd,
                                   env=None if env is None else dict(env),
                                   capture_output=True,
                                   text=True,
                                   check=False)
    except FileNotFoundError as error:
        raise DeliveryError(f'`{argv[0]}` is not installed') from error
    return completed.returncode, completed.stdout + completed.stderr


def at_least(level: str, step: str) -> bool:
    """Returns whether delivery ``level`` includes ``step``."""
    return LEVELS.index(level) >= LEVELS.index(step)


def stamp() -> str:
    """Returns a UTC time stamp for branch names, ``MMDD-HHMM``."""
    return datetime.datetime.now(datetime.timezone.utc).strftime('%m%d-%H%M')


def slug(name: str) -> str:
    """Turns a snake_case unit name into a branch name component."""
    return name.replace('_', '-').replace(':', '-').replace('@', '-')


def is_home(branch: str) -> bool:
    """Whether a branch is a home branch: ``main`` or a paper's branch."""
    return branch == DEFAULT_BRANCH or branch.startswith(PAPER_PREFIX)


@dataclasses.dataclass(frozen=True)
class Delivered:
    """What delivery did.

    Attributes:
        level: The requested level.
        branch: The branch that holds the work, or None.
        commits: Commits that the pipeline made or found on the branch.
        pushed: Whether the branch was pushed.
        pull_request: URL of the pull request, or None.
    """
    level: str = NONE
    branch: str | None = None
    commits: tuple[str, ...] = ()
    pushed: bool = False
    pull_request: str | None = None


class Repository:
    """The git work tree a pipeline runs in."""

    def __init__(self,
                 root: pathlib.Path,
                 runner: Runner = run_subprocess,
                 env: Mapping[str, str] | None = None):
        """Initializes the repository.

        Args:
            root: Repository root.
            runner: Runs git and gh; tests replace it.
            env: The environment of every git and gh command, for example a
                bot environment, or None for the launcher's own.
        """
        self.root = root
        self._runner = runner
        self._env = env

    def _run(self, *argv: str) -> str:
        code, output = self._runner(argv, self.root, self._env)
        if code != 0:
            raise DeliveryError(f'`{" ".join(argv)}` failed:\n{output.strip()}')
        return output.strip()

    def with_environment(self, env: Mapping[str, str]) -> 'Repository':
        """Returns the same work tree, with git and gh run in ``env``."""
        return Repository(self.root, self._runner, env)

    def in_tree(self, tree: pathlib.Path) -> 'Repository':
        """Returns another work tree of this repository, whose git and gh
        run as this one's."""
        return Repository(tree, self._runner, self._env)

    def git(self, *args: str) -> str:
        """Runs git and returns its output. Raises on a non-zero exit."""
        return self._run('git', *args)

    def branch(self) -> str:
        """Returns the current branch, or '' on a detached HEAD."""
        return self.git('branch', '--show-current')

    def is_clean(self) -> bool:
        """Whether no tracked file is changed and no untracked file is new.

        Ignored files, such as ``runs/`` and ``notes/``, do not count.
        """
        return not self.git('status', '--porcelain')

    def changed_paths(self) -> list[str]:
        """Lists what ``is_clean`` counts, one file per entry, sorted.

        That is: every tracked file that differs from HEAD, staged or not,
        including deleted ones, and every untracked file that is not
        ignored.
        """
        tracked = self.git('diff', '--name-only', '--no-renames', '-z', 'HEAD')
        untracked = self.git('ls-files', '--others', '--exclude-standard', '-z')
        return sorted(
            {path for path in f'{tracked}\0{untracked}'.split('\0') if path})

    def home(self, branch: str | None = None) -> str:
        """Returns the home of a branch (module docstring).

        Args:
            branch: The branch; defaults to the current one.

        Returns:
            The branch itself if it is a home branch, else the home that
            its configuration records, else ``main``.
        """
        branch = self.branch() if branch is None else branch
        if not branch or is_home(branch):
            return branch or DEFAULT_BRANCH
        code, output = self._runner(
            ('git', 'config', '--get', f'branch.{branch}.{HOME_KEY}'),
            self.root, self._env)
        found = output.strip() if code == 0 else ''
        return found if is_home(found) else DEFAULT_BRANCH

    def free_name(self, name: str) -> str:
        """Returns ``name``, or ``name-2``, ``name-3``, ..., the first that
        no local branch has."""
        found, number = name, 1
        while self._runner(
            ('git', 'show-ref', '--verify', '--quiet', f'refs/heads/{found}'),
                self.root, self._env)[0] == 0:
            number += 1
            found = f'{name}-{number}'
        return found

    def switch_new(self, branch: str) -> None:
        """Creates a branch at HEAD and switches to it, keeping changes.

        The new branch gets the home of the branch it leaves, if that is
        not ``main`` (module docstring).
        """
        home = self.home()
        self.git('switch', '-c', branch)
        if home != DEFAULT_BRANCH:
            self.git('config', f'branch.{branch}.{HOME_KEY}', home)

    def drop_empty_branch(self, branch: str, origin: str) -> bool:
        """Deletes a branch that has no commit of its own.

        Args:
            branch: The branch to delete.
            origin: The branch it was created from. HEAD switches to it.

        Returns:
            Whether the branch was deleted: only if it differs from
            ``origin`` and ``origin`` contains all of its commits.
        """
        if branch == origin or self.git('rev-list', f'{origin}..{branch}'):
            return False
        self.git('switch', '-q', origin)
        self.git('branch', '-d', branch)
        return True

    def commit(
        self,
        message: str,
        pathspecs: Sequence[str],
        exclude: Sequence[str] = ()) -> str | None:
        """Commits the changes under some paths, and nothing else.

        Args:
            message: The commit message.
            pathspecs: Paths whose changes, including new and deleted
                files, go into the commit.
            exclude: Paths under ``pathspecs`` that stay out.

        Returns:
            The new commit, or None if there was nothing to commit.
        """
        # git refuses a path that matches nothing, so keep only the paths
        # that exist or are tracked (a deleted file is still tracked).
        specs = [
            path for path in pathspecs
            if (self.root / path).exists() or self.git('ls-files', '--', path)
        ]
        if not specs:
            return None
        specs += [f':(exclude){path}' for path in exclude]
        self.git('add', '-A', '--', *specs)
        if not self.git('diff', '--cached', '--name-only', '--', *specs):
            return None
        self.git('commit', '-q', '-m', message, '--', *specs)
        return self.git('rev-parse', 'HEAD')

    def restore(self, files: Sequence[str]) -> None:
        """Returns files to their state in HEAD; deletes those HEAD lacks.

        Args:
            files: Paths of files, from the repository root.
        """
        for path in files:
            if self.git('ls-tree', '--name-only', 'HEAD', '--', path):
                self.git('checkout', '-q', 'HEAD', '--', path)
            else:
                self.git('rm', '-q', '-f', '--cached', '--ignore-unmatch', '--',
                         path)
                (self.root / path).unlink(missing_ok=True)

    def commits_since(self, base: str) -> list[str]:
        """Lists the commits on HEAD that ``base`` lacks, oldest first."""
        output = self.git('rev-list', '--reverse', f'{base}..HEAD')
        return output.split()

    def merge_base(self, other: str = DEFAULT_BRANCH) -> str:
        """Returns the commit where HEAD left ``other``."""
        return self.git('merge-base', other, 'HEAD')

    def push(self, branch: str) -> None:
        """Pushes the branch to ``origin`` and sets it as upstream."""
        self.git('push', '-u', REMOTE, branch)

    def find_pull_request(self, branch: str) -> dict | None:
        """Returns the open pull request of a branch, or None.

        Args:
            branch: The head branch.

        Returns:
            gh's description of the pull request: ``url`` and ``author``,
            which has ``login`` and ``is_bot``.
        """
        output = self._run('gh', 'pr', 'list', '--head', branch, '--state',
                           'open', '--json', 'url,author', '--jq',
                           '.[0] // empty')
        if not output:
            return None
        try:
            found = json.loads(output)
        except ValueError as error:
            raise DeliveryError(
                f'gh described the pull request of {branch} as {output!r}'
            ) from error
        return found if isinstance(found, dict) else None

    def open_pull_request(self,
                          branch: str,
                          title: str,
                          body: str,
                          draft: bool = False,
                          hold: bool = False) -> str:
        """Opens a pull request for a pushed branch, or finds the open one.

        Args:
            branch: The pushed branch.
            title: Title of a new pull request.
            body: Description of a new pull request.
            draft: Open a new one as a draft.
            hold: Open a new one with the label that keeps it for a person
                (``HOLD_LABEL``).

        Returns:
            The URL of the pull request.
        """
        existing = self.find_pull_request(branch)
        if existing:
            return str(existing.get('url', ''))
        output = self._run('gh', 'pr', 'create', '--base', DEFAULT_BRANCH,
                           '--head', branch, '--title', title, '--body', body,
                           *(('--draft',) if draft else ()),
                           *(('--label', HOLD_LABEL) if hold else ()))
        return output.splitlines()[-1] if output else ''

    def edit_pull_request(self, branch: str, body: str) -> None:
        """Replaces the description of a branch's open pull request."""
        self._run('gh', 'pr', 'edit', branch, '--body', body)

    def mark_ready(self, branch: str) -> None:
        """Marks a branch's open pull request as ready for review."""
        self._run('gh', 'pr', 'ready', branch)

    def remote_head(self, branch: str) -> str | None:
        """Returns the commit of a branch on ``origin``, or None if it has
        none."""
        listed = self.git('ls-remote', '--heads', REMOTE,
                          f'refs/heads/{branch}').split()
        return listed[0] if listed else None


def branch_for_agents(repository: Repository, name: str) -> str:
    """Returns the ``agent/`` branch for agents to commit on; creates none.

    Args:
        repository: The work tree.
        name: Branch to create when HEAD is on a home branch.

    Returns:
        The current branch if it is an ``agent/`` branch, else ``name``.

    Raises:
        DeliveryError: If the work tree is not clean, or HEAD is on a
            branch that is neither a home branch (``main`` or a paper's)
            nor an ``agent/`` branch.
    """
    if not repository.is_clean():
        raise DeliveryError(
            'the work tree has uncommitted changes; commit or stash them, '
            'because the agents will commit')
    current = repository.branch()
    if current.startswith(AGENT_PREFIX):
        return current
    if not is_home(current):
        raise DeliveryError(
            f'HEAD is on "{current or "a detached commit"}". Start from '
            f'{DEFAULT_BRANCH} or a {PAPER_PREFIX} branch, which gets a new '
            f'{AGENT_PREFIX} branch, or from an {AGENT_PREFIX} branch to '
            'continue it')
    return repository.free_name(name)


def _bot_slug(login: str) -> str:
    """Reduces a bot's login, ``app/<slug>`` or ``<slug>[bot]``, to the slug."""
    login = login.lower()
    login = login[len('app/'):] if login.startswith('app/') else login
    return login[:-len('[bot]')] if login.endswith('[bot]') else login


def check_author(pull_request: dict | None, bot_login: str | None) -> None:
    """Refuses to deliver a round as another identity than its author.

    The owner can approve a pull request only if the owner neither opened it
    nor pushed to it last. So a pull request opened by the bot must get its
    later rounds from the bot, and one opened by the owner from the owner.

    Args:
        pull_request: The branch's open pull request (``find_pull_request``),
            or None.
        bot_login: The bot's login if this delivery acts as the bot, else
            None.

    Raises:
        DeliveryError: If the pull request was opened by the other identity.
    """
    if pull_request is None:
        return
    author = pull_request.get('author') or {}
    login = str(author.get('login', ''))
    by_bot = bool(author.get('is_bot'))
    url = pull_request.get('url', '')
    if bot_login is None and by_bot:
        raise DeliveryError(
            f'the open pull request {url} was opened by {login}. Deliver its '
            'later rounds as the same identity: add --bot')
    if bot_login is not None and not (by_bot and
                                      _bot_slug(login) == _bot_slug(bot_login)):
        raise DeliveryError(
            f'the open pull request {url} was opened by {login}, not by '
            f'{bot_login}. Deliver its later rounds as the same identity: '
            'without --bot')


def publish(repository: Repository,
            level: str,
            branch: str,
            commits: Sequence[str],
            title: str,
            body: str,
            hold: bool = False) -> Delivered:
    """Pushes a branch and opens its pull request, as far as ``level`` says.

    Args:
        repository: The work tree.
        level: One of ``LEVELS``.
        branch: The branch that holds the commits.
        commits: The commits being delivered, for the record.
        title: Title of a new pull request.
        body: Description of a new pull request.
        hold: Open a new pull request with the label that keeps it for a
            person.

    Returns:
        What was done.
    """
    pushed = False
    url = None
    if at_least(level, PUSH) and commits:
        repository.push(branch)
        pushed = True
    if at_least(level, PR) and pushed:
        url = repository.open_pull_request(branch, title, body, hold=hold)
    return Delivered(level=level,
                     branch=branch,
                     commits=tuple(commits),
                     pushed=pushed,
                     pull_request=url)
