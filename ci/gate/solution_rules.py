"""Solutions in pull requests: checked by machines, without a review.

A solution (``loopgt.core.solutions``) is a result whose claim unit and
records are generated from a sealed or frozen challenge, and whose proof the
audit checks (``ci/lean/audit_gate.py``). A pull request that touches
solutions and no other result follows these rules in place of the review
rules of ``review_gate``, whoever its author is:

1.  It adds one solution, new at the base with every file of its result:
    its claim unit, its records and its evidence, and nothing else: no
    review, no source records. The evidence is the files of its proof's
    folder, which holds ``Proof.lean``, or for a solution at trust level L4
    its certificate, ``results/<claim>/certificate.json``, which names the
    side's type and the solution's value
    (``solutions.certificate_problems``); CI runs its checker with the base
    branch's tools, as for every certificate of a result (``docs/ci.md``).
    A proof may come with the data of a certificate checked in Lean,
    ``results/<claim>/lean_certificate.json``: its ``Proof.lean`` is then
    exactly what ``certificate-proof`` writes from it
    (``lean_certificates.problems``), so that the data it publishes is what
    the audit proves.
    It may also carry what its contributor reports of how it was made, as
    ``auto-solve`` writes it: the record of its runs, ``runs.json``, the
    published files of those runs, ``runs/<run id>/``, whose form
    ``run_records`` checks, and what its Solvers searched without success,
    ``searched.json`` (``loopgt.records.searched``), which has its form, is
    about its challenge and names only directions of it and runs of its
    record. Nothing checks that the runs happened or what they say: the
    site shows them as reported. A record of what was searched comes with
    nothing else: a pull request of failed attempts alone is not accepted
    (``searched_problems``). None of the files is a symbolic link or a
    submodule.
2.  Its claim unit and its records are what ``new-solution`` writes for it:
    the claim unit and the Markdown files byte for byte, and ``result.json``
    key for key, but for what its contributor declares
    (``solution_records``). Its status is ``candidate``.
3.  Its challenge, in the same domain, is sealed or frozen, not stale, and
    calibrated (``seal.uncalibrated``): a record of its calibration is in
    force, about the challenge's content as it is, and valid
    (``attestations.effective``), read with the runs that the tree
    publishes. A solution of a challenge whose
    definitions no theorem tests could solve a misstated question, and so
    could one of a challenge whose definitions changed after its seal.
4.  It beats every solution of the same challenge and side on the base that
    is not rejected: a larger lower bound, a smaller upper bound. A
    conjecture is solved once, by a proof or by a refutation.
5.  It does not contradict a solution of the other side on the base: a lower
    bound above the best upper bound, or equal to it while the lower side's
    predicate is strict (``RaisesLowerBound``). Both cannot hold for a
    challenge that is right, so the pull request fails and says that the
    challenge needs a look.

A reduction (``solutions``) is a solution under a hypothesis, the conjecture
challenge of another question. Its pull request may also add that challenge,
as a draft, if the base has none: exactly its two files, a conjecture of a
question that no register has yet, whose Lean file opens its namespace. The
owner's ``auto-challenge`` reviews it as it is and registers its question
once it seals it. A reduction beats every solution of the same side without
a hypothesis, and every reduction of the same side and hypothesis; it is
never compared with the other side, since a contradiction would only refute
its hypothesis.

The first solution that passes counts: the branch rulesets keep a pull
request up to date with ``main``, so two solutions never pass against the
same base. A pull request under the owner's rules may instead change
solutions that the base has, in two ways and no other:

*   ``seal-solutions`` sets their status after it sealed them without a
    review (``seal.seal_derived``), and changes nothing of ``result.json``
    but ``status``.
*   The operator's ``record-runs`` adds to the record of their runs:
    entries of ``runs.json`` and the published files of those runs,
    ``runs/<run id>/``. A solution takes its record along when a pipeline
    delivers it (rule 1); this is for the runs that no pipeline recorded
    with it, which would otherwise have no place in the solution's result,
    where the runs of every other result are. ``run_records`` checks what
    is added as for every record: entries and published files are only
    added, in their form. They are still what somebody reports, now the
    owner, and nothing checks them. What was searched, ``searched.json``,
    comes with its solution or not at all (``searched_problems``).
"""

from collections.abc import Sequence
import json
import pathlib

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import lean_certificates
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import run_files
from loopgt.records import searched
from loopgt.records import solution_records
from loopgt.records import unit_runs
from ci import git

_LINK = '120000'
_SUBMODULE = '160000'
_STRICT = 'RaisesLowerBound'
_STATUSES = ('candidate', 'verified')


def _json_at(root: pathlib.Path, revision: str, path: str) -> object:
    content = git.show(root, revision, path)
    if content is None:
        return None
    try:
        return json.loads(content)
    except ValueError:
        return None


def solution_at(root: pathlib.Path, revision: str,
                result_id: str) -> tuple[str, dict] | None:
    """Returns the domain and the claim's JSON of a solution at a revision.

    The claim says what a result is, wherever its record says that it
    belongs: a record that names another domain is one of the problems of
    the solution (rule 2 of the module docstring), and takes none of its
    checks away.

    Args:
        root: Any directory inside the repository.
        revision: The revision.
        result_id: A result's id, which is also its claim's name.

    Returns:
        None unless a domain has a claim of that name that names a
        challenge.
    """
    for path in git.files_at(root, revision, f'{paths.DOMAINS_DIR}/'):
        domain = path.split('/')[1]
        if (not domains.is_valid_name(domain) or
                path != solutions.json_file(domain, result_id)):
            continue
        claim = _json_at(root, revision, path)
        if isinstance(claim, dict) and 'challenge' in claim:
            return domain, claim
    return None


def _solutions_at(root: pathlib.Path, revision: str,
                  domain: str) -> list[solutions.Solution]:
    """Returns the solutions of a domain at a revision that are not
    rejected."""
    found = []
    prefix = f'{paths.DOMAINS_DIR}/{domain}/{domains.CLAIMS_DIR}/'
    for path in git.files_at(root, revision, prefix):
        claim = path[len(prefix):-len('.json')]
        if not path.endswith('.json') or '/' in claim:
            continue
        try:
            solution = solutions.parse_claim(_json_at(root, revision, path),
                                             domain, claim)
        except solutions.SolutionError:
            continue
        record = _json_at(root, revision,
                          f'{paths.RESULTS_DIR}/{claim}/{ledger.RECORD_NAME}')
        status = record.get('status') if isinstance(record, dict) else None
        if solution is not None and status != 'rejected':
            found.append(solution)
    return found


def _modes(root: pathlib.Path, head: str,
           changed: Sequence[str]) -> dict[str, str]:
    """Returns the git mode of each changed path that the head has."""
    if not changed:
        return {}
    found = {}
    output = git.run(root, 'ls-tree', '-r', '-z', head, '--', *changed)
    for line in output.split('\0'):
        if line:
            info, _, path = line.partition('\t')
            found[path] = info.split()[0]
    return found


def _race(new: solutions.Solution, lower_predicate: str | None,
          others: Sequence[solutions.Solution]) -> list[str]:
    """Applies rules 4 and 5 of the module docstring, and those of
    reductions."""
    # A reduction competes with the solutions without a hypothesis and the
    # reductions under its own; a solution without one, with the former.
    same = [
        other for other in others
        if other.question == new.question and other.assuming in (None,
                                                                 new.assuming)
    ]
    if new.side in (solutions.PROOF, solutions.REFUTATION):
        settled = [
            other.claim
            for other in same
            if other.side in (solutions.PROOF, solutions.REFUTATION)
        ]
        where = (f', under the hypothesis {new.assumed} or none'
                 if new.assuming else '')
        return [
            f'{new.unit}: the conjecture of {new.challenge} is already '
            f'settled{where} by {", ".join(settled)}'
        ] if settled else []
    problems = []
    values = [other.value for other in same if other.side == new.side]
    if values:
        best = max(values) if new.side == challenges.LOWER else min(values)
        if (new.side == challenges.LOWER and new.value <= best or
                new.side == challenges.UPPER and new.value >= best):
            problems.append(f'{new.unit}: the {new.side} bound {new.value} '
                            f'does not beat {best}, which a solution on the '
                            'base proves')
    other_side = (challenges.UPPER
                  if new.side == challenges.LOWER else challenges.LOWER)
    # A reduction is not compared with the other side: a contradiction would
    # only refute its hypothesis.
    values = [
        other.value
        for other in same
        if other.side == other_side and not other.assuming
    ]
    if values and not new.assuming:
        lower, upper = ((new.value,
                         min(values)) if new.side == challenges.LOWER else
                        (max(values), new.value))
        if lower > upper or (lower == upper and lower_predicate == _STRICT):
            problems.append(
                f'{new.unit}: the lower bound {lower} and the upper bound '
                f'{upper} of {new.challenge} cannot both hold. If both proofs '
                'pass the audit, the challenge itself is wrong: report it '
                '(agents/prompts/join.md, "A problem with a question")')
    return problems


def _check_records(root: pathlib.Path, solution: solutions.Solution,
                   expected: dict[str, str]) -> list[str]:
    """Applies rule 2 of the module docstring to the records."""
    problems = []
    record_path = (f'{solution_records.result_dir(solution.claim)}/'
                   f'{ledger.RECORD_NAME}')
    for path, text in expected.items():
        found = root / path
        if path == record_path:
            continue
        if not found.is_file() or found.read_text(encoding='utf-8',
                                                  errors='replace') != text:
            problems.append(f'{path} is not what `new-solution` writes for '
                            f'{solution.unit}')
    try:
        record = json.loads((root / record_path).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return problems + [f'{record_path} is missing or not JSON']
    declared = record.get(solution_records.DECLARED) if isinstance(
        record, dict) else None
    problems += [
        f'{record_path}: {problem}'
        for problem in solution_records.declared_problems(declared)
    ]
    if not problems and record != json.loads(expected[record_path]):
        problems.append(f'{record_path} is not what `new-solution` writes for '
                        f'{solution.unit}, apart from what it declares')
    return problems


def _load_new(
    root: pathlib.Path, head: str, result_id: str
) -> tuple[solutions.Solution, challenges.Challenge, dict[str, str]]:
    """Reads a new solution, its challenge and the files it should have.

    Raises:
        ValueError: If one of them cannot be read; the message says why.
    """
    found = solution_at(root, head, result_id)
    if found is None:
        raise ValueError('not a solution at the head')
    try:
        solution = solutions.parse_claim(found[1], found[0], result_id)
        challenge = challenges.load(root, found[0], solution.question)
        record = json.loads((root / solution_records.result_dir(result_id) /
                             ledger.RECORD_NAME).read_text(encoding='utf-8'))
        declared = (record.get(solution_records.DECLARED) if isinstance(
            record, dict) else None)
        expected = solution_records.texts(
            root, solution, declared if isinstance(declared, dict) else {})
    except (solutions.SolutionError, domains.DomainError,
            challenges.ChallengeError, solution_records.SolutionRecordsError,
            OSError) as error:
        raise ValueError(str(error)) from error
    return solution, challenge, expected


def _is_runs(result_id: str, path: str) -> bool:
    """Whether a path is a solution's record of runs or a published file of
    one of its runs."""
    directory = solution_records.result_dir(result_id)
    return (path == f'{directory}/{unit_runs.FILE_NAME}' or
            path.startswith(f'{run_files.directory(directory)}/'))


def is_reported(result_id: str, path: str) -> bool:
    """Whether a path is one of what a solution's contributor reports
    (rule 1 of the module docstring): its record of runs, the published
    files of its runs or its record of what was searched."""
    return _is_runs(result_id, path) or path == searched.path(result_id)


def _check_files(root: pathlib.Path, base: str, head: str,
                 solution: solutions.Solution, expected: dict[str, str],
                 changed: Sequence[str]) -> list[str]:
    """Applies rule 1 of the module docstring.

    A reduction's pull request may also add the files of its hypothesis
    (``_assumed_files``), which ``_check_assumed`` checks.
    """
    statement = solutions.statement_file(domains.load(root, solution.domain),
                                         solution.claim)
    folder = f'{statement[:-len(".lean")]}/'
    allowed = set(expected) | set(_assumed_files(root, base, solution))
    if not solution.certificate:
        allowed.add(lean_certificates.data_file(solution.claim))
    problems = [
        f'{path}: a pull request that adds the solution {solution.unit} '
        'changes nothing but its claim, its records, its evidence and what '
        'its contributor reports of its runs'
        for path in changed
        if path not in allowed and path != solution.certificate and
        not is_reported(solution.claim, path) and
        (solution.certificate or not path.startswith(folder))
    ]
    at_base = {
        path for path in expected if git.show(root, base, path) is not None
    }
    at_base.update(
        git.files_at(root, base,
                     f'{solution_records.result_dir(solution.claim)}/'))
    problems += [
        f'{path}: the solution {solution.unit} exists at the base'
        for path in sorted(at_base)
    ]
    if solution.certificate:
        problems += solutions.certificate_problems(root, solution)
    elif not (root / folder / solutions.PROOF_FILE).is_file():
        problems.append(f'{folder}{solutions.PROOF_FILE} is missing')
    else:
        problems += lean_certificates.problems(root, solution)
    problems += [
        f'{path}: a symbolic link or a submodule'
        for path, mode in _modes(root, head, changed).items()
        if mode in (_LINK, _SUBMODULE)
    ]
    return problems


def _check_searched(root: pathlib.Path, solution: solutions.Solution,
                    challenge: challenges.Challenge) -> list[str]:
    """Checks a new solution's record of what was searched (rule 1)."""
    where = searched.path(solution.claim)
    if not (root / where).is_file():
        return []
    try:
        entries = searched.parse((root / where).read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError, searched.SearchedError) as error:
        return [f'{where}: {error}']
    problems = [f'{where}: {problem}' for problem in searched.problems(entries)]
    if problems:
        return problems
    if challenge.kind == challenges.CONJECTURE:
        directions = (solutions.PROOF, solutions.REFUTATION)
    else:
        directions = tuple(challenge.sides)
    known = unit_runs.ids(
        unit_runs.readable(
            unit_runs.path(root, solution_records.result_dir(solution.claim))))
    for number, entry in enumerate(entries, 1):
        if entry['challenge'] != solution.challenge:
            problems.append(f'{where}: entry {number} is about '
                            f'{entry["challenge"]}, not about the challenge '
                            f'of its solution, {solution.challenge}')
        if entry['side'] not in directions:
            problems.append(f'{where}: entry {number}: {solution.challenge} '
                            f'has no direction "{entry["side"]}"')
        if entry['run_id'] not in known:
            problems.append(
                f'{where}: entry {number}: the run {entry["run_id"]} has no '
                f'entry in the record of runs of {solution.unit}')
    return problems


def searched_problems(root: pathlib.Path, base: str, head: str,
                      changed: Sequence[str]) -> list[str]:
    """Refuses a record of what was searched that no new solution brings.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        changed: The paths that the pull request changes.

    Returns:
        One message per record of what was searched that the pull request
        adds or changes, but for that of a solution it adds (rule 1).
    """
    problems = []
    for path in filter(searched.is_record, changed):
        result_id = path.split('/')[1]
        if (solution_at(root, head, result_id) is None or
                solution_at(root, base, result_id) is not None):
            problems.append(
                f'{path}: what was searched without success comes only with '
                'the solution that the pull request adds; a pull request of '
                'failed attempts alone is not accepted')
    return problems


def _assumed_files(root: pathlib.Path, base: str,
                   solution: solutions.Solution) -> list[str]:
    """The files of a reduction's hypothesis that its pull request adds."""
    if not solution.assuming or git.show(
            root, base, challenges.json_file(solution.domain,
                                             solution.assuming)) is not None:
        return []
    domain = domains.load(root, solution.domain)
    return [
        challenges.json_file(solution.domain, solution.assuming),
        challenges.lean_file(domain, solution.assuming)
    ]


def _check_assumed(root: pathlib.Path, base: str,
                   solution: solutions.Solution) -> list[str]:
    """Checks the hypothesis that a reduction's pull request adds."""
    files = _assumed_files(root, base, solution)
    if not files:
        return []
    problems = [
        f'{path} is missing: the hypothesis of {solution.unit} has both files'
        for path in files
        if not (root / path).is_file()
    ]
    if git.show(root, base, files[1]) is not None:
        problems.append(f'{files[1]}: the Lean file of {solution.assumed} '
                        'exists at the base')
    if problems:
        return problems
    try:
        found = challenges.load(root, solution.domain, solution.assuming)
        registers = questions.all_registers(root)
    except (challenges.ChallengeError, questions.QuestionsError) as error:
        return [str(error)]
    if found.kind != challenges.CONJECTURE:
        problems.append(f'{solution.assumed}: a reduction assumes a '
                        'conjecture')
    if any(solution.assuming in register for register in registers.values()):
        problems.append(
            f'{solution.assumed}: "{solution.assuming}" is a question of a '
            'register; draft its challenge in a pull request of its own')
    namespace = challenges.namespace(solution.domain, solution.assuming)
    # As Lean reads it: a carriage return alone ends no line.
    text = (root / files[1]).read_bytes().decode('utf-8', 'replace')
    if f'\nnamespace {namespace}\n' not in f'\n{text}':
        problems.append(f'{files[1]}: its definitions are in the namespace '
                        f'{namespace}, which it opens with `namespace '
                        f'{namespace}`')
    return problems


def _check_new(root: pathlib.Path, base: str, head: str, result_id: str,
               changed: Sequence[str]) -> list[str]:
    """Applies rules 1 to 5 of the module docstring to a new solution."""
    try:
        solution, challenge, expected = _load_new(root, head, result_id)
    except ValueError as error:
        return [f'{result_id}: {error}']
    problems = _check_files(root, base, head, solution, expected, changed)
    problems += _check_searched(root, solution, challenge)
    problems += _check_assumed(root, base, solution)
    problems += solutions.check(root, solution.domain, result_id)
    problems += _check_records(root, solution, expected)
    if seal.level(root, solution.challenge) == seal.DRAFT:
        problems.append(f'{solution.unit}: the challenge {solution.challenge} '
                        'is a draft; a solution counts only against a sealed '
                        'or frozen challenge')
    else:
        reason = seal.uncalibrated(root, solution.challenge)
        if reason:
            problems.append(f'{solution.unit}: the challenge '
                            f'{solution.challenge} is not calibrated, so no '
                            f'solution of it counts: {reason}')
    lower = challenge.sides.get(challenges.LOWER)
    problems += _race(solution, lower.predicate if lower else None,
                      _solutions_at(root, base, solution.domain))
    return problems


def _owned(root: pathlib.Path, domain_name: str, result_id: str,
           path: str) -> bool:
    """Whether a path is a file of a solution: its claim, records or proof."""
    if path.startswith(f'{solution_records.result_dir(result_id)}/'):
        return True
    try:
        domain = domains.load(root, domain_name)
    except domains.DomainError:
        return False
    statement = solutions.statement_file(domain, result_id)
    return path in (solutions.json_file(domain_name, result_id),
                    statement) or path.startswith(statement[:-len('.lean')] +
                                                  '/')


def _check_sealed(root: pathlib.Path, base: str, head: str, result_id: str,
                  changed: Sequence[str]) -> list[str]:
    """Checks a pull request that changes a solution of the base: its
    status, and what it adds to the record of its runs, which
    ``run_records`` checks (module docstring)."""
    record_path = f'{paths.RESULTS_DIR}/{result_id}/{ledger.RECORD_NAME}'
    domain_name = solution_at(root, base, result_id)[0]
    problems = [
        f'{path}: a pull request may change only the status of the solution '
        f'{result_id}, in {record_path}, and add to the record of its runs'
        for path in changed
        if path != record_path and not _is_runs(result_id, path) and
        _owned(root, domain_name, result_id, path)
    ]
    before = _json_at(root, base, record_path)
    after = _json_at(root, head, record_path)
    if not isinstance(before, dict) or not isinstance(after, dict):
        return problems + [f'{record_path} is missing or not JSON']
    if {
            k: v for k, v in before.items() if k != 'status'
    } != {
            k: v for k, v in after.items() if k != 'status'
    }:
        problems.append(f'{record_path}: a pull request changes nothing of a '
                        'solution of the base but its status')
    if after.get('status') not in _STATUSES:
        problems.append(f'{record_path}: a solution is {" or ".join(_STATUSES)}'
                        f', not {after.get("status")}')
    return problems


def hypothesis_files(root: pathlib.Path, base: str, head: str,
                     result_ids: Sequence[str]) -> set[str]:
    """Returns the files of the new hypotheses that reductions bring along.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        result_ids: The solutions that the pull request touches.
    """
    found: set[str] = set()
    for result_id in result_ids:
        if solution_at(root, base, result_id) is not None:
            continue
        at_head = solution_at(root, head, result_id)
        try:
            solution = solutions.parse_claim(at_head[1], at_head[0],
                                             result_id) if at_head else None
        except solutions.SolutionError:
            solution = None
        if solution is not None:
            found.update(_assumed_files(root, base, solution))
    return found


def check(root: pathlib.Path, base: str, head: str, result_ids: Sequence[str],
          changed: Sequence[str], strict: bool) -> list[str]:
    """Applies the rules of the module docstring.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        result_ids: The solutions that the pull request touches, each a
            solution at the head (``solution_at``).
        changed: The paths that the pull request changes.
        strict: Whether the pull request gets the strict rules.

    Returns:
        One message per problem.
    """
    new = [
        result_id for result_id in result_ids
        if solution_at(root, base, result_id) is None
    ]
    old = [result_id for result_id in result_ids if result_id not in new]
    problems = []
    if len(new) > 1 or (new and old):
        problems.append('a pull request adds one solution, and changes no '
                        'other: this one touches ' + ', '.join(result_ids))
    for result_id in new:
        problems += _check_new(root, base, head, result_id, changed)
    if old and strict:
        problems.append('under the strict rules a pull request does not change '
                        'a solution that the base has: ' + ', '.join(old))
    for result_id in old if not strict else ():
        problems += _check_sealed(root, base, head, result_id, changed)
    return problems
