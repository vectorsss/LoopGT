"""Challenges in pull requests: what may change them, and how.

A challenge (``loopgt.core.challenges``) is a unit of two files,
``domains/<d>/challenges/<question>.json`` and the Lean file
``Challenges/<Question>.lean`` below the domain's Lean directory. Its
calibration is evidence about it, apart from that content: the list of its
targets, ``domains/<d>/challenges/<question>/calibration.json``, and their
statements, ``Challenges/<Question>/Calibration.lean``; the proofs are in the
folder ``Challenges/<Question>/Calibration/``. The owner's pipeline,
``auto-challenge``, reviews and seals one, and adds its review,
``domains/<d>/challenges/<question>_review_agent.md``. The review of a
calibration made after the seal, ``<question>/calibration_review_agent.md``,
comes with the owner's ``attest``.
A path *belongs to challenges* if it is in a domain's ``challenges/``
directory or is a Lean file in a ``Challenges/`` directory outside every
claim's folder; a file in ``challenges/<question>/`` belongs to the
challenge of that question.

*   A pull request that touches results changes no path that belongs to
    challenges: a claim does not edit the question it answers
    (``review_gate``).
*   Under the strict rules, a pull request that changes a path that belongs
    to challenges drafts one new challenge and does nothing else. It adds
    the challenge's two files, which the base does not have, and may add
    its calibration, both files of it, and the proofs of the calibration.
    In ``challenges/<question>/`` it adds ``calibration.json`` and nothing
    else but the records of the challenge's sources, ``sources.json``
    (``loopgt.records.sources``), and the declaration of a certificate
    module (below), and no review and no list of unverified sources, which
    the owner's pipeline writes from its review. The JSON file has the
    form of ``challenges`` and names an open question of the domain's
    register, and the domain's Setup is sealed or frozen. The Lean file
    opens the challenge's namespace, and the calibration's file the
    calibration's. The draft stays at the level
    ``draft`` until the owner's pipeline seals it, with a calibration that
    the audit proves (``loopgt.core.seal``). The Lean lint reads the Lean
    files like any other (``lean_lint``).
*   Such a draft may also add the challenge's certificate module
    (``lean_certificates``): its declaration,
    ``challenges/<question>/certificate.json``, and its Lean file,
    ``Challenges/<Question>/Certificate.lean``, both of them. Or, under the
    strict rules, a pull request adds those two files alone to a challenge
    that the base has, sealed or not, if it has none yet. Neither needs a
    review: a wrong ``check`` or ``check_sound`` proves no solution. The
    declaration has its form and serves a direction of the challenge, and
    the Lean file opens the certificate module's namespace. A certificate
    module is never changed this way, so that no solution that rests on it
    breaks.
"""

from collections.abc import Sequence
import pathlib
import re

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import lean_certificates
from loopgt.records import questions
from loopgt.records import sources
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
    """Maps the Lean files of every challenge in the tree, and the folder of
    its calibration's proofs, to the challenge."""
    found = {}
    for name in domains.list_names(root):
        try:
            domain = domains.load(root, name)
        except domains.DomainError:
            continue
        for question in challenges.ids(domain.path):
            for path in (challenges.lean_file(domain, question),
                         challenges.calibration_file(domain, question),
                         challenges.calibration_proof_dir(domain, question),
                         lean_certificates.lean_file(domain, question)):
                found[path] = (name, question)
    return found


def _challenge_of(path: str, lean_files: dict[str, _Key]) -> _Key | None:
    """Returns the domain and question of a challenge's file, or None.

    The files of a challenge are its JSON file, its review, the files in
    ``challenges/<question>/``, its Lean files, its certificate module and
    the proofs of its calibration.
    """
    parts = path.split('/')
    if (len(parts) >= 4 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == challenges.DIR):
        if len(parts) > 4:
            return parts[1], parts[3]
        for suffix in ('.json', seal.CHALLENGE_REVIEW_SUFFIX):
            if parts[3].endswith(suffix):
                return parts[1], parts[3][:-len(suffix)]
    if path in lean_files:
        return lean_files[path]
    return next((key for folder, key in lean_files.items()
                 if folder.endswith('/') and path.startswith(folder)), None)


def _content_problems(root: pathlib.Path, domain: str, question: str,
                      lean_files: Sequence[str]) -> list[str]:
    """Checks what a new challenge's files say, and what it is about.

    Args:
        root: A work tree of the pull request's head commit.
        domain: The challenge's domain.
        question: Its question.
        lean_files: Its Lean file, and its calibration's if it has one.
    """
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
    spaces = (challenges.namespace(domain, question),
              challenges.calibration_namespace(domain, question))
    for lean_file, namespace in zip(lean_files, spaces):
        # As Lean reads it: a carriage return alone ends no line.
        text = (root / lean_file).read_bytes().decode('utf-8', 'replace')
        if not re.search(rf'^namespace {re.escape(namespace)}\s*$', text, re.M):
            problems.append(f'{lean_file}: its definitions are in the '
                            f'namespace {namespace}, which it opens with '
                            f'`namespace {namespace}`')
    return problems


def _unit_files(root: pathlib.Path, domain: domains.Domain, question: str,
                changed: Sequence[str]) -> list[str]:
    """The files of a drafted challenge: its JSON file and Lean file, and
    both files of its calibration if the pull request adds one of them or
    the tree has its ``calibration.json``."""
    files = [
        challenges.json_file(domain.name, question),
        challenges.lean_file(domain, question)
    ]
    calibration = [
        challenges.calibration_json(domain.name, question),
        challenges.calibration_file(domain, question)
    ]
    if set(calibration) & set(changed) or (root / calibration[0]).exists():
        files += calibration
    return files


def _certificate_files(domain: domains.Domain, question: str) -> list[str]:
    """The files of a challenge's certificate module: its declaration and
    its Lean file."""
    return [
        lean_certificates.declaration_file(domain.name, question),
        lean_certificates.lean_file(domain, question)
    ]


def _certificate_problems(root: pathlib.Path, base: str, domain: domains.Domain,
                          question: str) -> list[str]:
    """Checks the certificate module that a pull request adds to a
    challenge: both files, new at the base, the declaration in its form and
    the Lean file in its namespace."""
    unit = f'{domain.name}@{question}'
    files = _certificate_files(domain, question)
    problems = [
        f'{path}: the certificate module of {unit} exists at the base; a pull '
        'request adds one, and changes none'
        for path in files
        if git.show(root, base, path) is not None
    ]
    problems += [
        f'{path} is missing: a certificate module has its declaration and '
        'its Lean file' for path in files if not (root / path).is_file()
    ]
    if problems:
        return problems
    try:
        lean_certificates.load_declaration(
            root, challenges.load(root, domain.name, question))
    except (challenges.ChallengeError,
            lean_certificates.CertificateError) as error:
        problems.append(str(error))
    namespace = lean_certificates.namespace(domain.name, question)
    text = (root / files[1]).read_bytes().decode('utf-8', 'replace')
    if not re.search(rf'^namespace {re.escape(namespace)}\s*$', text, re.M):
        problems.append(f'{files[1]}: its definitions are in the namespace '
                        f'{namespace}, which it opens with `namespace '
                        f'{namespace}`')
    return problems


def _file_problems(root: pathlib.Path, base: str, domain: domains.Domain,
                   question: str, changed: Sequence[str],
                   files: Sequence[str]) -> list[str]:
    """Checks that a draft changes its own files alone, and adds them."""
    unit = f'{domain.name}@{question}'
    proofs = challenges.calibration_proof_dir(domain, question)
    records = sources.challenge_path(domain.name, question)
    problems = [
        f'{path}: a pull request that drafts the challenge {unit} changes '
        f'nothing but {", ".join(files)}, the proofs in {proofs}, the records '
        f'of its sources, {records}, and its certificate module'
        for path in sorted(
            set(changed) - set(files) -
            set(_certificate_files(domain, question)) - {records})
        if not path.startswith(proofs)
    ]
    if records in changed and git.show(root, base, records) is not None:
        problems.append(f'{records}: the records of the challenge {unit} exist '
                        'at the base; a draft adds them')
    for path in files:
        if git.show(root, base, path) is not None:
            problems.append(f'{path}: the challenge {unit} exists at the base; '
                            'a pull request drafts a new challenge, and the '
                            'owner\'s pipeline revises and seals it')
        elif not (root / path).is_file():
            problems.append(f'{path} is missing: a challenge has its JSON '
                            'file, its Lean file and, if it has a '
                            'calibration, both files of it')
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
    certificate = _certificate_files(domain, question)
    if set(owned) <= set(certificate) and git.show(
            root, base, challenges.json_file(domain_name,
                                             question)) is not None:
        return [
            f'{path}: a pull request that adds the certificate module of '
            f'{unit} changes nothing else'
            for path in sorted(set(changed) - set(certificate))
        ] + _certificate_problems(root, base, domain, question)
    files = _unit_files(root, domain, question, changed)
    problems = _file_problems(root, base, domain, question, changed, files)
    if set(certificate) & set(changed):
        problems += _certificate_problems(root, base, domain, question)
    return problems or _content_problems(root, domain_name, question,
                                         [files[1], *files[3:]])
