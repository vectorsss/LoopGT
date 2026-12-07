"""Open questions that the seals of solutions retire (``seal_solutions``).

``seal-solutions`` retires each open question that the solutions it seals
settle (``loopgt.pipelines.settled``): the register,
``domains/<d>/questions.json``, marks it ``answered`` by one of them, and its
section leaves ``domains/<d>/frontier.md``
(``loopgt.records.questions.retire``). A pull
request that touches a result leaves the open questions alone
(``review_gate``), but for this one: under the owner's rules, a pull request
that changes only solutions that its base has, which is what
``seal-solutions`` delivers, alone or as a paper's stage of seals, may
change them so, and in no other way.

Whether a solution settles its challenge is the pipeline's to say. The gate
checks that each change is a retirement: a question that was open is now
answered by a solution of its challenge that the pull request seals, and
nothing else of its record changed; the sections of those questions leave
the list, and nothing else of it changes.
"""

from collections.abc import Sequence
import pathlib

from loopgt.records import frontier
from loopgt.records import questions
from ci.gate import solution_rules
from ci import git


def sealed(root: pathlib.Path, base: str, head: str, solved: Sequence[str],
           strict: bool) -> dict[str, tuple[str, str]]:
    """Returns the solutions that a pull request may retire questions with.

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        solved: The solutions that it touches (``solution_rules.check``).
        strict: Whether it gets the strict rules.

    Returns:
        The domain and the question of each solution, by its claim's name:
        under the owner's rules, those of a pull request that changes only
        solutions that its base has; nothing otherwise.
    """
    if strict or not solved or any(
            solution_rules.solution_at(root, base, claim) is None
            for claim in solved):
        return {}
    found = {}
    for claim in solved:
        at_head = solution_rules.solution_at(root, head, claim)
        if at_head is not None:
            found[claim] = (at_head[0], str(at_head[1].get('challenge')))
    return found


def checked(path: str, solutions: dict[str, tuple[str, str]]) -> bool:
    """Whether ``problems`` checks the changes of a path: the open questions
    or the register of a domain of the solutions."""
    return (frontier.is_frontier(path) or questions.is_register(path)) and (
        path.split('/')[1] in {domain for domain, _ in solutions.values()})


def problems(root: pathlib.Path, base: str, head: str,
             solutions: dict[str, tuple[str, str]]) -> list[str]:
    """Checks that a pull request changes the open questions only to retire
    those that its solutions answer (module docstring).

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        solutions: As ``sealed`` returns them.

    Returns:
        One message per file that changes otherwise.
    """
    found = []
    for domain in sorted({domain for domain, _ in solutions.values()}):
        answers = {
            claim: question
            for claim, (where, question) in solutions.items()
            if where == domain
        }
        name = questions.path(domain)
        retired = _retired(
            *(_register(root, revision, name) for revision in (base, head)),
            answers)
        if retired is None:
            found.append(
                f'{name}: seals change the open questions only to retire '
                'those that the solutions they seal settle: each question '
                'that changes was open and is answered by one of them, a '
                'solution of its challenge, and nothing else of it changes')
        listed = frontier.path(domain)
        texts = [(git.show(root, revision, listed) or
                  b'').decode('utf-8', 'replace') for revision in (base, head)]
        if texts[1] != frontier.without_questions(texts[0], retired or []):
            found.append(
                f'{listed}: seals take out of the list the sections of the '
                'questions they retire, and change nothing else of it')
    return found


def _retired(before: dict[str, dict] | None, after: dict[str, dict] | None,
             answers: dict[str, str]) -> list[str] | None:
    """Returns the questions that a register retires as answered by the
    solutions, by their claims' names, or None if it changes otherwise."""
    if before is None or after is None or set(after) != set(before):
        return None
    retired = []
    for question, entry in before.items():
        new = after[question]
        if new == entry:
            continue
        claim = new.get('answered_by')
        if (entry.get('status') != questions.OPEN or
                answers.get(claim) != question or new != dict(
                    entry, status=questions.ANSWERED, answered_by=claim)):
            return None
        retired.append(question)
    return retired


def _register(root: pathlib.Path, revision: str,
              name: str) -> dict[str, dict] | None:
    """Reads a register at a revision: {} if it is absent, None if it does
    not read as ``questions`` reads it."""
    text = git.show(root, revision, name)
    if text and git.mode(root, revision, name) not in git.REGULAR:
        return None
    try:
        return questions.parse(text)
    except questions.QuestionsError:
        return None
