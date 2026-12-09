"""Scaffold for new domain packs and claims.

``new_domain`` copies ``templates/domain`` to ``domains/<name>`` and
``templates/lean`` to ``lean/LoopGT/Domains/<CamelName>``, filling
in the placeholders ``__NAME__`` and ``__CAMEL__``. Certificate checkers
are scaffolded only when asked: ``templates/checkers`` then adds
``checkers.py`` and empty fixture directories to the pack. The new files
are drafts: before any research runs, a human reviews the Setup and adds
it to ``FROZEN``, or an agent reviews it and ``seal`` seals it.

``new_claim`` writes a claim of a domain from ``templates/claim``: its
``claims/<claim>.json``, its statement file ``Claims/<Claim>.lean`` and its
proof module ``Claims/<Claim>/Proof.lean``, with every name in the claim's
namespace (``claim_namespace``). ``new_challenge`` writes a challenge of an
open question from ``templates/challenge``: its ``challenges/<question>.json``
and its Lean file ``Challenges/<Question>.lean``, and the material of its
calibration, an empty ``challenges/<question>/calibration.json`` and
``Challenges/<Question>/Calibration.lean`` (``challenges``), and if asked
its certificate module and declaration (``lean_certificates``).
``new_solution`` writes a solution of a sealed or frozen challenge: a claim
generated from it, with its records (``solution_records``) and a proof left
as ``sorry``, or the data of a certificate that ``certificate-proof`` turns
into the proof. ``new_informal`` writes an informal result of a sealed,
calibrated challenge, a proof in natural language that Lean does not check:
its records and the ``proof.md`` to write (``informal_new``).
``docs/domain_packs.md`` describes the layout.

The templates are package data, next to this module
(``loopgt/records/templates``), so that the scaffold works from
an installed package too.
"""

import json
import pathlib

import fractions

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import lean_certificates
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import solution_records

TEMPLATES = pathlib.Path(__file__).resolve().parent / 'templates'
_NAME_PLACEHOLDER = '__NAME__'
_CAMEL_PLACEHOLDER = '__CAMEL__'
_LEAN_ROOT_FILE = 'LoopGT.lean'
_LEAN_DOMAINS = ('LoopGT', 'Domains')
_LEAN_CLAIMS = 'Claims'
_PROOF_FILE = 'Proof.lean'


def camel_case(name: str) -> str:
    """Converts a snake_case domain name to a Lean module name component."""
    return ''.join(part.capitalize() for part in name.split('_'))


def claim_namespace(domain: str, claim: str) -> str:
    """Returns the Lean namespace of a claim's declarations.

    Args:
        domain: The domain name, in snake_case.
        claim: The claim name, in snake_case.

    Returns:
        ``LoopGT.<Domain>.<Claim>``: the domain's namespace, then
        the claim's name in CamelCase.
    """
    return f'{_LEAN_DOMAINS[0]}.{camel_case(domain)}.{camel_case(claim)}'


def _render(text: str, name: str) -> str:
    return (text.replace(_NAME_PLACEHOLDER,
                         name).replace(_CAMEL_PLACEHOLDER, camel_case(name)))


def _copy_tree(source: pathlib.Path, destination: pathlib.Path,
               name: str) -> list[pathlib.Path]:
    written = []
    for path in sorted(source.rglob('*')):
        if not path.is_file():
            continue
        target = destination / _render(
            path.relative_to(source).as_posix(), name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(_render(path.read_text(encoding='utf-8'), name),
                          encoding='utf-8')
        written.append(target)
    return written


def new_domain(root: pathlib.Path,
               name: str,
               checkers: bool = False) -> list[pathlib.Path]:
    """Creates a draft domain pack.

    Args:
        root: Repository root.
        name: Name of the new pack, in snake_case.
        checkers: Also scaffold ``checkers.py`` and ``fixtures/``.

    Returns:
        The files that were written.

    Raises:
        domains.DomainError: If the name is invalid or already taken.
    """
    if not domains.is_valid_name(name):
        raise domains.DomainError(
            f'"{name}" is not a valid domain name: use snake_case')
    camel = camel_case(name)
    pack_dir = root / paths.DOMAINS_DIR / name
    lean_dir = root.joinpath(paths.LEAN_DIR, *_LEAN_DOMAINS, camel)
    if pack_dir.exists() or lean_dir.exists():
        raise domains.DomainError(f'Domain "{name}" already exists')
    written = _copy_tree(TEMPLATES / 'domain', pack_dir, name)
    if checkers:
        written += _copy_tree(TEMPLATES / 'checkers', pack_dir, name)
    written += _copy_tree(TEMPLATES / 'lean', lean_dir.parent, name)
    lean_root = root / paths.LEAN_DIR / _LEAN_ROOT_FILE
    import_line = f'public import {".".join(_LEAN_DOMAINS)}.{camel}'
    content = lean_root.read_text(encoding='utf-8')
    if import_line not in content.splitlines():
        lean_root.write_text(content.rstrip('\n') + f'\n{import_line}\n',
                             encoding='utf-8')
        written.append(lean_root)
    return written


def _claim_values(domain: domains.Domain, claim: str) -> dict[str, str]:
    """The placeholders of ``templates/claim`` and their values."""
    camel = camel_case(claim)
    theorem = camel[0].lower() + camel[1:]
    return {
        '__CLAIM_MODULE__': f'{domain.lean_module}.{_LEAN_CLAIMS}.{camel}',
        '__DOMAIN_MODULE__': domain.lean_module,
        '__NAMESPACE__': claim_namespace(domain.name, claim),
        '__STATEMENT__': f'Stmt_{theorem}',
        '__THEOREM__': theorem,
        '__CLAIM__': claim,
        '__CAMEL__': camel,
        '__DOMAIN__': domain.name,
    }


def _claim_files(root: pathlib.Path, domain: domains.Domain,
                 claim: str) -> dict[pathlib.Path, str]:
    """The files of a new claim and their contents."""
    values = _claim_values(domain, claim)
    folder = root.joinpath(domain.lean_dir, _LEAN_CLAIMS, values['__CAMEL__'])
    namespace = values['__NAMESPACE__']
    files = {
        domain.path / domains.CLAIMS_DIR / f'{claim}.json':
            json.dumps(
                {
                    'theorem': f'{namespace}.{values["__THEOREM__"]}',
                    'statement': f'{namespace}.{values["__STATEMENT__"]}'
                },
                indent=2) + '\n'
    }
    for path, template in ((folder.with_suffix('.lean'), 'Claim.lean'),
                           (folder / _PROOF_FILE, _PROOF_FILE)):
        text = (TEMPLATES / 'claim' / template).read_text(encoding='utf-8')
        for placeholder, value in values.items():
            text = text.replace(placeholder, value)
        files[path] = text
    return files


def new_claim(root: pathlib.Path, domain_name: str,
              claim: str) -> list[pathlib.Path]:
    """Creates a draft claim of a domain, with a proof module of its own.

    Args:
        root: Repository root.
        domain_name: The domain the claim is about.
        claim: The claim's name, in snake_case. It is also its result id.

    Returns:
        The files that were written: the claim file, the statement file and
        the proof module. The statement and the proof are ``sorry``.

    Raises:
        domains.DomainError: If the domain does not load, the name is
            invalid, or a file or the folder of the claim already exists.
    """
    domain = domains.load(root, domain_name)
    if not domains.is_valid_name(claim):
        raise domains.DomainError(
            f'"{claim}" is not a valid claim name: use snake_case')
    files = _claim_files(root, domain, claim)
    existing = [
        path.relative_to(root).as_posix()
        for path in (*files, next(reversed(files)).parent)
        if path.exists()
    ]
    if existing:
        raise domains.DomainError(
            f'Claim "{claim}" already exists: {", ".join(existing)}')
    for path, text in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf-8')
    return list(files)


def _json_text(value: object) -> str:
    """JSON in the repository's format for records and challenges."""
    return json.dumps(value, indent=2, ensure_ascii=False) + '\n'


def _challenge_json(question: str, kind: str, value_type: str) -> str:
    """The JSON file of a new challenge, with its baselines left empty."""
    record: dict = {'question': question, 'kind': kind}
    if kind == challenges.BOUND:
        for side in challenges.SIDES:
            record[side] = {
                'predicate': challenges.PREDICATES[side][0],
                'type': value_type,
                'baseline': '',
            }
    return _json_text(record)


def _calibration_json(domain_name: str, question: str) -> str:
    """The list of the targets of a new challenge's calibration: empty."""
    return _json_text({'challenge': f'{domain_name}@{question}', 'targets': []})


def new_challenge(root: pathlib.Path,
                  domain_name: str,
                  question: str,
                  kind: str = challenges.BOUND,
                  value_type: str = challenges.VALUE_TYPES[0],
                  certificate: str | None = None) -> list[pathlib.Path]:
    """Creates a draft challenge of an open question.

    Args:
        root: Repository root.
        domain_name: The question's domain.
        question: The question's id, open in the domain's register.
        kind: ``bound`` or ``conjecture``.
        value_type: For a bound, the type of a solution's value.
        certificate: A direction whose solutions may give the data of an
            instance (``lean_certificates``): ``lower`` or ``upper`` for a
            bound, ``proof`` or ``refutation`` for a conjecture; None for
            none.

    Returns:
        The files that were written: the JSON file, whose baselines are empty
        until the drafter fills them, the Lean file, whose definitions are
        ``sorry``, and the material of its calibration: ``calibration.json``,
        which lists no target yet, and ``Calibration.lean``, which has no
        statement yet. With a direction, then the declaration of its
        certificate and its certificate module, whose ``check`` and
        ``check_sound`` are ``sorry``.

    Raises:
        domains.DomainError: If the domain does not load, the question is not
            open in its register, an argument is not one of its choices, or
            a file of the challenge already exists.
    """
    domain = domains.load(root, domain_name)
    if kind not in challenges.KINDS:
        raise domains.DomainError(
            f'"{kind}" is not a kind: use {" or ".join(challenges.KINDS)}')
    if value_type not in challenges.VALUE_TYPES:
        raise domains.DomainError(f'"{value_type}" is not a type: use one of '
                                  f'{", ".join(challenges.VALUE_TYPES)}')
    directions = (challenges.SIDES if kind == challenges.BOUND else
                  (solutions.PROOF, solutions.REFUTATION))
    if certificate is not None and certificate not in directions:
        raise domains.DomainError(
            f'a {kind} takes a certificate on {" or ".join(directions)}, not '
            f'on {certificate}')
    try:
        record = questions.load(root, domain_name).get(question)
    except questions.QuestionsError as error:
        raise domains.DomainError(
            f'{questions.path(domain_name)}: {error}') from error
    if record is None or record.get('status') != questions.OPEN:
        raise domains.DomainError(f'"{question}" is not an open question in '
                                  f'{questions.path(domain_name)}')
    files = {
        root / challenges.json_file(domain_name, question):
            _challenge_json(question, kind, value_type),
        root / challenges.lean_file(domain, question):
            _challenge_lean(domain, question, kind, value_type),
        root / challenges.calibration_json(domain_name, question):
            _calibration_json(domain_name, question),
        root / challenges.calibration_file(domain, question):
            _fill(
                'Calibration.lean', {
                    '__CHALLENGE_MODULE__':
                        challenges.module(domain, question),
                    '__NAMESPACE__':
                        challenges.calibration_namespace(domain.name, question),
                    '__QUESTION__':
                        question,
                    '__DOMAIN__':
                        domain.name,
                }),
    }
    if certificate is not None:
        files.update(
            _certificate_files(root, domain, question, certificate, value_type))
    existing = [
        path.relative_to(root).as_posix() for path in files if path.exists()
    ]
    if existing:
        raise domains.DomainError(
            f'Challenge "{question}" already exists: {", ".join(existing)}')
    for path, text in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf-8')
    return list(files)


def _challenge_lean(domain: domains.Domain, question: str, kind: str,
                    value_type: str) -> str:
    """The Lean file of a new challenge."""
    return _fill(
        'Bound.lean' if kind == challenges.BOUND else 'Conjecture.lean', {
            '__DOMAIN_MODULE__': domain.lean_module,
            '__NAMESPACE__': challenges.namespace(domain.name, question),
            '__QUESTION__': question,
            '__DOMAIN__': domain.name,
            '__TYPE__': value_type,
        })


def _certificate_files(root: pathlib.Path, domain: domains.Domain,
                       question: str, side: str,
                       value_type: str) -> dict[pathlib.Path, str]:
    """The declaration and the certificate module of a new challenge."""
    bound = side in challenges.SIDES
    conclusion = {
        challenges.LOWER: 'lower c',
        challenges.UPPER: 'upper c',
        solutions.PROOF: challenges.STATEMENT,
        solutions.REFUTATION: f'¬ {challenges.STATEMENT}',
    }[side]
    declaration = {
        'challenge': f'{domain.name}@{question}',
        'side': side,
        'objects': [['entries']],
    }
    return {
        root / lean_certificates.declaration_file(domain.name, question):
            json.dumps(declaration, indent=2) + '\n',
        root / lean_certificates.lean_file(domain, question):
            _fill(
                'Certificate.lean', {
                    '__CHALLENGE_MODULE__':
                        challenges.module(domain, question),
                    '__NAMESPACE__':
                        lean_certificates.namespace(domain.name, question),
                    '__QUESTION__':
                        question,
                    '__DOMAIN__':
                        domain.name,
                    '__SIDE__':
                        side,
                    '__AT__':
                        ' at `c`' if bound else '',
                    '__PARAMETER__':
                        f'(c : {value_type}) ' if bound else '',
                    '__ARGUMENT__':
                        'c ' if bound else '',
                    '__CONCLUSION__':
                        conclusion,
                }),
    }


def _fill(template: str, values: dict[str, str]) -> str:
    """A template of a challenge's files, with its placeholders filled."""
    text = (TEMPLATES / 'challenge' / template).read_text(encoding='utf-8')
    for placeholder, value in values.items():
        text = text.replace(placeholder, value)
    return text


def _check_certified(challenge: challenges.Challenge, side: str,
                     value: fractions.Fraction) -> None:
    """Checks that a side takes a certificate of the value."""
    taken = challenge.sides.get(side)
    if taken is None or taken.certificate is None:
        raise domains.DomainError(f'the challenge {challenge.unit} takes no '
                                  f'certificate on the side "{side}"')
    if value <= taken.certificate.threshold:
        raise domains.DomainError(
            f'a certified value is above the threshold '
            f'{taken.certificate.threshold}, which {value} is not')


def _check_assumable(root: pathlib.Path, domain_name: str, question: str,
                     assuming: str) -> None:
    """Checks that a reduction may assume the conjecture ``assuming``."""
    if not challenges.is_valid_question(assuming) or assuming == question:
        raise domains.DomainError(
            f'"{assuming}" is not the id of another question')
    if (root / challenges.json_file(domain_name, assuming)).exists():
        try:
            found = challenges.load(root, domain_name, assuming)
        except challenges.ChallengeError as error:
            raise domains.DomainError(str(error)) from error
        if found.kind != challenges.CONJECTURE:
            raise domains.DomainError(f'a reduction assumes a conjecture, and '
                                      f'{found.unit} is a {found.kind}')
        return
    try:
        solution_records.find_domain(root, assuming)
    except solution_records.SolutionRecordsError:
        return
    raise domains.DomainError(
        f'"{assuming}" is a question of a register without a challenge: draft '
        'its challenge in a pull request of its own first')


def _in_lean(root: pathlib.Path, challenge: challenges.Challenge,
             side: str) -> bool:
    """Whether a challenge's certificate module serves a direction."""
    try:
        declaration = lean_certificates.load_declaration(root, challenge)
    except lean_certificates.CertificateError as error:
        raise domains.DomainError(str(error)) from error
    return declaration is not None and declaration.side == side


def _solution(root: pathlib.Path,
              question: str,
              side: str,
              value: str | None,
              certificate: bool = False,
              assuming: str | None = None) -> tuple[solutions.Solution, bool]:
    """Checks the arguments of ``new_solution``.

    Returns:
        The solution, and whether it gives the data of a certificate that
        its challenge's certificate module checks in Lean.
    """
    try:
        domain_name = solution_records.find_domain(root, question)
        challenge = challenges.load(root, domain_name, question)
    except (solution_records.SolutionRecordsError,
            challenges.ChallengeError) as error:
        raise domains.DomainError(str(error)) from error
    if seal.level(root, challenge.unit) == seal.DRAFT:
        raise domains.DomainError(
            f'the challenge {challenge.unit} is a draft: a solution counts '
            'only against a sealed or frozen challenge')
    sides = (challenge.sides if challenge.kind == challenges.BOUND else
             (solutions.PROOF, solutions.REFUTATION))
    if side not in sides:
        raise domains.DomainError(
            f'the challenge {challenge.unit} is solved by '
            f'{" or ".join(sides)}, not by {side}')
    parsed: fractions.Fraction | None = None
    if side in challenges.SIDES:
        try:
            parsed = solutions.parse_value(value)
        except solutions.SolutionError as error:
            raise domains.DomainError(str(error)) from error
        problem = solutions.type_problem(parsed,
                                         challenge.sides[side].value_type)
        if problem:
            raise domains.DomainError(problem)
    elif value is not None:
        raise domains.DomainError(f'a {side} takes no value')
    if certificate and assuming:
        raise domains.DomainError('a reduction gives a proof, not a '
                                  'certificate')
    in_lean = certificate and _in_lean(root, challenge, side)
    if certificate and not in_lean:
        _check_certified(challenge, side, parsed)
    if assuming:
        _check_assumable(root, domain_name, question, assuming)
    claim = solutions.claim_name(question, side, parsed, assuming)
    return solutions.Solution(
        domain_name, claim, question, side, parsed,
        solutions.certificate_path(claim)
        if certificate and not in_lean else None, assuming), in_lean


def _solution_files(root: pathlib.Path,
                    solution: solutions.Solution,
                    declared: dict,
                    in_lean: bool = False) -> dict[str, str]:
    """The files of a new solution, its proof last, and their texts.

    For a reduction whose conjecture has no challenge yet, the files of a
    draft conjecture challenge come first. A solution that gives the data of
    a certificate checked in Lean (``in_lean``) has its data before its
    proof, which waits for the data.
    """
    domain = domains.load(root, solution.domain)
    files = {}
    if solution.assuming and not (root / challenges.json_file(
            solution.domain, solution.assuming)).exists():
        files[challenges.json_file(solution.domain,
                                   solution.assuming)] = (_challenge_json(
                                       solution.assuming, challenges.CONJECTURE,
                                       challenges.VALUE_TYPES[0]))
        files[challenges.lean_file(domain,
                                   solution.assuming)] = (_challenge_lean(
                                       domain, solution.assuming,
                                       challenges.CONJECTURE,
                                       challenges.VALUE_TYPES[0]))
    try:
        files.update(solution_records.texts(root, solution, declared))
    except solution_records.SolutionRecordsError as error:
        raise domains.DomainError(str(error)) from error
    if solution.certificate:
        files[solution.certificate] = solution_records.certificate_text(
            solution, challenges.load(root, solution.domain, solution.question))
        return files
    proof = lean_certificates.proof_file(domain, solution.claim)
    if in_lean:
        files[lean_certificates.data_file(
            solution.claim)] = lean_certificates.data_text(solution)
        files[proof] = lean_certificates.placeholder_text(domain, solution)
        return files
    files[proof] = solution_records.proof_text(domain, solution)
    return files


def new_solution(root: pathlib.Path,
                 question: str,
                 side: str,
                 value: str | None = None,
                 agent: str = '',
                 model: str = '',
                 certificate: bool = False,
                 assuming: str | None = None) -> list[pathlib.Path]:
    """Creates a solution of a sealed or frozen challenge.

    Args:
        root: Repository root.
        question: The id of the challenge's question.
        side: ``lower`` or ``upper`` for a bound, ``proof`` or ``refutation``
            for a conjecture.
        value: For a bound, the value, such as ``17/12``.
        agent: The agent that the contributor declares, for ``declared``.
        model: The model that the contributor declares.
        certificate: Give a certificate instead of a proof. On a direction
            that the challenge's certificate module serves, the data of an
            instance, from which ``certificate-proof`` writes the proof
            (``lean_certificates``, trust level L1); otherwise, on a side
            that takes one, a certificate that a checker decides (trust
            level L4).
        assuming: Write a reduction that assumes the conjecture challenge
            of this question, in the same domain. If it has no challenge,
            a draft conjecture challenge comes first, for a question that no
            register has yet.

    Returns:
        The files that were written: a new hypothesis's challenge, the claim
        unit and the records, which the gate compares with what this writes,
        and last the proof, ``sorry``, or the certificate, which holds only
        the value; or the data of a certificate checked in Lean, still
        empty, and the proof that waits for it.

    Raises:
        domains.DomainError: If the question has no challenge, the challenge
            is a draft, the side or the value does not fit it, or a file of
            the solution already exists.
    """
    solution, in_lean = _solution(root, question, side, value, certificate,
                                  assuming)
    files = _solution_files(root, solution, {
        'agent': agent,
        'model': model
    }, in_lean)
    existing = sorted(
        path for path in (*files, solution_records.result_dir(solution.claim))
        if (root / path).exists())
    if existing:
        raise domains.DomainError(
            f'Solution "{solution.claim}" already exists: '
            f'{", ".join(existing)}')
    written = []
    for path, text in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text, encoding='utf-8')
        written.append(root / path)
    return written


def new_informal(root: pathlib.Path,
                 question: str,
                 side: str,
                 value: str | None = None) -> list[pathlib.Path]:
    """Creates an informal result of a sealed, calibrated challenge: a proof
    in natural language of one of its sides
    (``loopgt.records.informal_new``).

    Args:
        root: Repository root.
        question: The id of the challenge's question.
        side: ``lower`` or ``upper`` for a bound, ``proof`` or ``refutation``
            for a conjecture.
        value: For a bound, the value, such as ``17/12``.

    Returns:
        The files that were written: the record and ``claim.md``, which the
        ledger compares with what this writes, and last ``proof.md``, with
        its section "Statement" started and the rest to write.

    Raises:
        domains.DomainError: If no register has the question, the value
            does not read, the result may not be claimed
            (``informal_new.cannot_claim``) or it already exists.
    """
    try:
        domain_name = solution_records.find_domain(root, question)
        parsed = (solutions.parse_value(value)
                  if side in challenges.SIDES else None)
    except (solution_records.SolutionRecordsError,
            solutions.SolutionError) as error:
        raise domains.DomainError(str(error)) from error
    if side not in challenges.SIDES and value is not None:
        raise domains.DomainError(f'a {side} takes no value')
    results, _ = ledger.load_all(root)
    reasons = informal_new.cannot_claim(root, results, domain_name, question,
                                        side, parsed)
    files = None if reasons else informal_new.files(root, domain_name, question,
                                                    side, parsed)
    if files is None and not reasons:
        reasons.append(f'the question "{question}" has no number in '
                       f'{questions.path(domain_name)}')
    if reasons:
        raise domains.DomainError(
            f'no informal result of {domain_name}@{question}: ' +
            '; '.join(reasons))
    folder = root / paths.RESULTS_DIR / informal.result_id(
        question, side, parsed)
    if folder.exists():
        raise domains.DomainError(
            f'the informal result "{folder.name}" already exists')
    written = []
    for path, text in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text, encoding='utf-8')
        written.append(root / path)
    return written
