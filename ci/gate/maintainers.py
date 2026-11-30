"""Maintainers: whose pull requests get the owner's rules.

The gate has two sets of rules (``docs/ci.md``, "Whose rules apply"). A pull
request gets the *owner's rules* only if its author is a maintainer and its
branch does not start with ``agent/``, the prefix under which a maintainer's
own agents work. Every other pull request gets the *strict rules*, whatever
its branch is called: one from an outside user, from any bot, or from nobody
the gate can name.

``ci/maintainers.txt`` lists the maintainers: one GitHub login per line, ``#``
starts a comment. ``load`` reads it from the directory of this module, so the
list always comes from the same tree as the code that reads it. In the gate
that is ``main``, never the tree of the pull request, which could otherwise
name its own author. It is a file and not a repository variable because a
variable that is missing, empty or renamed changes the answer without any
pull request.

A list that cannot be read makes the checks fail for everybody (exit code 2).
The gate runs from ``main``, so such a list would also stop the pull request
that repairs it. ``change_problems`` therefore refuses a pull request whose
list cannot be read, or keeps none of the present maintainers.
"""

from collections.abc import Iterable
import dataclasses
import pathlib
import re

from ci import git

LIST_PATH = 'ci/maintainers.txt'
AGENT_BRANCH_PREFIX = 'agent/'

# The list next to this module (module docstring).
_LIST_FILE = pathlib.Path(__file__).resolve().parents[1] / 'maintainers.txt'
# A GitHub login. The brackets of a bot's login, "<app>[bot]", do not match.
_LOGIN = re.compile(r'[A-Za-z0-9](?:-?[A-Za-z0-9]){0,38}')


class MaintainersError(ValueError):
    """The list of maintainers cannot be read."""


@dataclasses.dataclass(frozen=True)
class Rules:
    """Which rules a pull request gets, and why.

    Attributes:
        strict: Whether it gets the strict rules, not the owner's.
        reason: Why, as a clause.
        branch: The pull request's head branch.
        author: The login of its author.
    """
    strict: bool
    reason: str
    branch: str
    author: str

    def __str__(self) -> str:
        name = 'the strict rules' if self.strict else 'the owner\'s rules'
        return (f'{name}, because {self.reason} (branch "{self.branch}", '
                f'author "{self.author}")')


def parse(text: str) -> frozenset[str]:
    """Reads a list of maintainers.

    Args:
        text: The content of a ``ci/maintainers.txt``.

    Returns:
        The logins, in lower case: GitHub ignores their case.

    Raises:
        MaintainersError: If a line is not a login of a person, or the list
            names nobody.
    """
    logins = set()
    for line in text.splitlines():
        login = line.split('#', 1)[0].strip()
        if not login:
            continue
        if not _LOGIN.fullmatch(login):
            raise MaintainersError(
                f'{LIST_PATH}: "{login}" is not the GitHub login of a person')
        logins.add(login.lower())
    if not logins:
        raise MaintainersError(f'{LIST_PATH} names no maintainer')
    return frozenset(logins)


def load() -> frozenset[str]:
    """Reads the maintainers from the tree this code comes from.

    Returns:
        The logins, in lower case.

    Raises:
        MaintainersError: If the file cannot be read or ``parse`` refuses it.
    """
    try:
        return parse(_LIST_FILE.read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError) as error:
        raise MaintainersError(f'cannot read {LIST_PATH}: {error}') from error


def rules(branch: str, author: str, logins: Iterable[str]) -> Rules:
    """Says which rules a pull request gets.

    Args:
        branch: The pull request's head branch.
        author: The login of its author. Case does not matter.
        logins: The maintainers, in lower case (``load``).

    Returns:
        The rules, with the reason.
    """
    if author.lower() not in logins:
        return Rules(True, 'its author is not a maintainer', branch, author)
    if branch.startswith(AGENT_BRANCH_PREFIX):
        return Rules(
            True, 'its branch is an agent\'s, whoever opened the pull request',
            branch, author)
    return Rules(False, 'its author is a maintainer', branch, author)


def change_problems(root: pathlib.Path, base: str, head: str,
                    logins: Iterable[str]) -> list[str]:
    """Checks the list of a pull request that changes it.

    Args:
        root: Any directory inside the repository.
        base: The revision the pull request started from.
        head: The pull request's last commit.
        logins: The present maintainers, in lower case (``load``).

    Returns:
        One message per problem; empty if the list is unchanged or sound.
    """
    if LIST_PATH not in git.changed_between(root, base, head):
        return []
    content = git.show(root, head, LIST_PATH)
    try:
        if content is None:
            raise MaintainersError(f'{LIST_PATH} is missing')
        new = parse(content.decode('utf-8', 'replace'))
    except MaintainersError as error:
        return [
            f'{error}. Once merged, it would fail the gate for everybody, also '
            'for the pull request that repairs it'
        ]
    if new.isdisjoint(logins):
        return [
            f'{LIST_PATH} keeps none of the present maintainers. Add the new '
            'ones in one pull request and remove the old ones in a later one, '
            'so that a misspelt login locks nobody out'
        ]
    return []
