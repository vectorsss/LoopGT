"""Challenges in pull requests: what may change them, and how.

A challenge (``loopgt.core.challenges``) is a unit of two files,
``domains/<d>/challenges/<question>.json`` and the Lean file
``Challenges/<Question>.lean`` below the domain's Lean directory. The
owner's pipeline, ``auto-challenge``, reviews and seals one, and adds its
review, ``domains/<d>/challenges/<question>_review_agent.md``. A path
*belongs to challenges* if it is in a domain's ``challenges/`` directory or
is a Lean file in a ``Challenges/`` directory outside every claim's folder.

*   A pull request that touches results changes no path that belongs to
    challenges: a claim does not edit the question it answers
    (``review_gate``).
*   Under the strict rules, a pull request that changes a path that belongs
    to challenges drafts one new challenge and does nothing else. It adds
    exactly the challenge's two files, which the base does not have, and
    no review. The JSON file has the form of ``challenges``, names an open
    question of the domain's register, and the domain's Setup is sealed or
    frozen. The Lean file opens the challenge's namespace. The draft stays
    at the level ``draft`` until the owner's pipeline seals it. The Lean
    lint reads the Lean file like any other (``lean_lint``).
"""

from collections.abc import Sequence
import pathlib
import re

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import questions
from ci import git

_LEAN = re.compile(rf'{paths.LEAN_DIR}/.+/{challenges.LEAN_DIR}/.+\.lean')
# A challenge, as its domain and its question.
_Key = tuple[str, str]
# A claim's own folder, which may hold any Lean file (``review_gate``).
_CLAIM_FOLDER = '/Claims/'


def belongs_to_challenges(path: str) -> bool:
    """Whether a path, from the root, belongs to challenges."""
    parts = path.split('/')
    if (len(parts) >= 4 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == challenges.DIR):
        return True
    return _LEAN.fullmatch(path) is not None and _CLAIM_FOLDER not in path


def _lean_files(root: pathlib.Path) -> dict[str, _Key]:
    """Maps the Lean file of every challenge in the tree to the challenge."""
    found = {}
    for name in domains.list_names(root):
        try:
            domain = domains.load(root, name)
        except domains.DomainError:
            continue
        for question in challenges.ids(domain.path):
            found[challenges.lean_file(domain, question)] = (name, question)
    return found


def _challenge_of(path: str, lean_files: dict[str, _Key]) -> _Key | None:
    """Returns the domain and question of a challenge's file, or None.

    The files of a challenge are its JSON file, its review and its Lean file.
    """
    parts = path.split('/')
    if (len(parts) == 4 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == challenges.DIR):
        for suffix in ('.json', seal.CHALLENGE_REVIEW_SUFFIX):
            if parts[3].endswith(suffix):
                return parts[1], parts[3][:-len(suffix)]
    return lean_files.get(path)


def _content_problems(root: pathlib.Path, domain: str, question: str,
                      lean_file: str) -> list[str]:
    """Checks what a new challenge's files say, and what it is about."""
    unit = f'{domain}@{question}'
    problems = []
    try:
        challenges.load(root, domain, question)
    except challenges.ChallengeError as error:
        problems.append(str(error))
    try:
        record = questions.load(root, domain).get(question)
    except questions.QuestionsError as error:
        record = None
        problems.append(f'{questions.path(domain)}: {error}')
    if record is None or record.get('status') != questions.OPEN:
        problems.append(f'{unit}: "{question}" is not an open question in '
                        f'{questions.path(domain)}')
    if seal.level(root, domain) == seal.DRAFT:
        problems.append(f'{unit}: the Setup of {domain} is a draft; a '
                        'challenge is drafted on a sealed or frozen Setup')
    namespace = challenges.namespace(domain, question)
    text = (root / lean_file).read_text(encoding='utf-8', errors='replace')
    if not re.search(rf'^namespace {re.escape(namespace)}\s*$', text, re.M):
        problems.append(f'{lean_file}: its definitions are in the namespace '
                        f'{namespace}, which it opens with `namespace '
                        f'{namespace}`')
    return problems


def check_strict(root: pathlib.Path, base: str,
                 changed: Sequence[str]) -> list[str]:
    """Applies the strict rule of the module docstring.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from.
        changed: The paths that the pull request changes.

    Returns:
        One message per problem; none if the pull request changes no path
        that belongs to challenges.
    """
    owned = sorted(path for path in changed if belongs_to_challenges(path))
    if not owned:
        return []
    lean_files = _lean_files(root)
    found = [_challenge_of(path, lean_files) for path in owned]
    drafts = sorted(set(found) - {None})
    if len(drafts) != 1 or None in found:
        return [
            'a pull request that changes challenges drafts exactly one new '
            'challenge: its JSON file domains/<d>/challenges/<question>.json '
            'and its Lean file (docs/domain_packs.md, "Challenges"); this one '
            f'changes {", ".join(owned)}'
        ]
    domain_name, question = drafts[0]
    unit = f'{domain_name}@{question}'
    try:
        domain = domains.load(root, domain_name)
    except domains.DomainError as error:
        return [f'{unit}: the domain does not load: {error}']
    files = [
        challenges.json_file(domain_name, question),
        challenges.lean_file(domain, question)
    ]
    problems = [
        f'{path}: a pull request that drafts the challenge {unit} changes '
        f'nothing but {" and ".join(files)}'
        for path in sorted(set(changed) - set(files))
    ]
    for path in files:
        if git.show(root, base, path) is not None:
            problems.append(f'{path}: the challenge {unit} exists at the base; '
                            'a pull request drafts a new challenge, and the '
                            'owner\'s pipeline revises and seals it')
        elif not (root / path).is_file():
            problems.append(f'{path} is missing: a challenge has both files')
    return problems or _content_problems(root, domain_name, question, files[1])
