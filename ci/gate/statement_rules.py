"""What the gate checks of the statements that a domain keeps.

A domain keeps the statement of a question that its owner wrote down in
``domains/<d>/statements/<id>_statement.md`` (``loopgt.records.statement``):
the text without its hints, which the paper that lists the question commits
with it (``loopgt.pipelines.paper_statement``). The question's section in
the list can be rewritten, and it leaves the list when the question is
answered. The kept statement is what the question was listed from, and the
paper's record holds its digest.

Under the strict rules such a file enters with its question and stays as it
was (``problems``):

1.  A pull request adds it only with the question ``<id>`` that it adds to
    the domain's register.
2.  It is a statement (``statement.parse``) without hints: no agent before
    the Solvers is given the hints, and a file of the repository is open to
    every agent.
3.  A pull request changes or removes no statement that the base holds.
4.  Nothing else enters the folder.

Under the owner's rules the folder is the owner's.
"""

from collections.abc import Sequence
import pathlib

from loopgt.records import questions
from loopgt.records import statement
from ci import git


def kept_by(path: str, domain: str) -> bool:
    """Whether a path lies in the folder of statements of a domain, so that
    the rules of this module decide on it."""
    return statement.folder_of(path) == domain


def _added_questions(root: pathlib.Path, base: str, domain: str) -> set[str]:
    """Returns the questions that the head's register of a domain has and
    the base's has not; none if a register cannot be read."""
    name = questions.path(domain)
    file = root / name
    try:
        before = questions.parse(git.show(root, base, name))
        after = questions.parse(file.read_bytes() if file.is_file() else None)
    except questions.QuestionsError:
        return set()
    return set(after) - set(before)


def _text_problems(root: pathlib.Path, path: str, question: str) -> list[str]:
    """Applies rule 2 to a statement that the pull request adds."""
    try:
        read = statement.parse(f'{question}.md',
                               (root / path).read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError, statement.StatementError) as error:
        return [f'{path}: not a statement: {error}']
    if read.hints:
        return [
            f'{path}: a kept statement has no section "{statement.HINTS}": '
            'no agent before the Solvers is given the hints'
        ]
    return []


def problems(root: pathlib.Path, base: str,
             changed: Sequence[str]) -> list[str]:
    """Applies the rules of the module docstring, under the strict rules.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from.
        changed: The files that differ between the two.

    Returns:
        The problems, which make the gate fail.
    """
    found = []
    added: dict[str, set[str]] = {}
    for path in sorted(changed):
        domain = statement.folder_of(path)
        if domain is None:
            continue
        kept = statement.kept(path)
        if kept is None:
            found.append(
                f'{path}: the folder holds the statements of the questions '
                f'of {domain}, each as <id>_statement.md, and nothing else')
            continue
        question = kept[1]
        if git.show(root, base, path) is not None:
            found.append(
                f'{path}: the statement of {question} stays as it was: a '
                'pull request under the strict rules adds a statement with '
                'its question, and changes or removes none')
            continue
        if domain not in added:
            added[domain] = _added_questions(root, base, domain)
        if question not in added[domain]:
            found.append(
                f'{path}: a statement enters with its question, and this '
                f'pull request does not add {question} to '
                f'{questions.path(domain)}')
            continue
        found.extend(_text_problems(root, path, question))
    return found
