"""Result review gate: every result a pull request touches carries a review.

A pull request *touches* a result ``<id>`` if it changes anything under
``results/<id>/``, the claim file ``domains/<d>/claims/<id>.json``, the
claim's statement file ``Claims/<Id>.lean`` or a file in the claim's folder
``Claims/<Id>/``, which holds its proof (``docs/domain_packs.md``). For each
touched result:

1.  ``results/<id>/review.md`` exists and ends with two non-empty lines:
    the grade, ``SIGNIFICANCE: SUBSTANTIVE``, ``INCREMENTAL`` or
    ``KNOWN``, and then the verdict, ``VERDICT: APPROVE``, ``REVISE`` or
    ``REJECT`` (``agents/prompts/review_rubric.md``).
2.  The review is newer than what it reviews. The *reviewed files* are the
    claim unit (the claim file and the statement file; the proof in the
    claim's folder is checked by the audit, not reviewed) and everything in
    ``results/<id>/`` except the review files
    (``review.md``, ``review_*.md``), ``summary.md``, the record of runs
    ``runs.json`` and the published files of its runs in ``runs/``
    (``ci/gate/run_records.py``) and the bookkeeping
    fields of ``result.json`` (``status``, ``review_verdict``,
    ``review_significance``, ``human_signoff``, ``review_run``,
    ``unverified_sources``), which ``agents/prompts/research_loop.md``
    updates after the review. If the pull request changes a reviewed file,
    the last commit that changes ``review.md`` comes strictly after the
    last commit that changes a reviewed file. The source records,
    ``sources.json``, are a reviewed file, with two exceptions: a commit that
    only appends sources that were not read in full is bookkeeping, and a
    pull request may add the records of a result that is already sealed or
    frozen, and fill in its ``title`` in ``result.json``, without a new
    review, if it changes nothing else about the result (``source_records``).
3.  A record with status ``verified``, ``approved`` or ``accepted`` needs
    ``VERDICT: APPROVE``, and ``approved`` and ``accepted`` also need
    ``SIGNIFICANCE: SUBSTANTIVE``. Once a record has ``review_verdict`` or
    ``review_significance``, they equal the verdict and the grade in
    ``review.md``. A record that the pull request raises to ``approved``
    also needs a second review by another model (``second_review_problems``,
    ``loopgt.pipelines.second_review``): ``results/<id>/review_second.md``
    with ``SIGNIFICANCE: SUBSTANTIVE`` and ``VERDICT: APPROVE``, left by a
    published run that, as a seal asks of its review run
    (``seal.content_review_problems``), reviewed the content that the seal
    holds, and that ran on another model than the review run of the seal
    (``unit_runs.same_model``). A record raised to ``accepted`` is a human's
    decision and needs none, and a record ``approved`` before needs none.
4.  If the claim is sealed, the seal records this review: same file, same
    sha256, an approving verdict and a run that played the reviewing role.
    Every seal that the pull request adds or changes in ``sealed.lock``
    holds, whatever its unit (``seal``): its files are the unit's content as
    it is, and its ``imports`` what that content rests on now
    (``seal.imports``). A seal with a review names the unit's review file,
    with its sha256 and an approving verdict, and a run of the reviewing
    role whose record the tree publishes (``run_files``): a completed review
    of the unit's content (``review_kind`` ``content``), a run of its own
    that no other run started (``parent_run``), that saw the files and the
    imports that the seal holds and left the review that the seal names
    (``review_sha256``), as ``seal`` asks of it
    (``seal.content_review_problems``). A seal without a review is derived
    (``seal.seal_derived``): its claim is a
    solution whose files are what ``new-solution`` writes, of a challenge
    that is sealed or frozen, the seal names that challenge, side and value,
    and it relies on the effective calibrations (``attestations.effective``)
    of its challenge and of the conjecture that it assumes, and on no other
    record. The seal
    of a solution that the pull request touches and does not change, while
    the solution's status says that a check passed (``verified``,
    ``approved`` or ``accepted``), still counts while each record it relies
    on, or the effective record of the same unit and kind about the same
    bytes, is effective (``attestations.effective_for``). Every record that
    the pull request appends to ``sealed.lock`` is valid
    (``attestations.problems``), read with the runs that the tree
    publishes, never with a machine's ``runs/``, and is the one of its unit
    and kind in force and valid; one of origin ``seal`` or ``attest`` is
    about the content of its unit's seal, from its time on, and pins what
    its material imports (``seal_checks``).
5.  No record of origin ``migrate`` is appended. The one migration of the
    seals to schema 2 wrote those that exist, which stay valid
    (``attestations``), and nothing writes one again.
6.  A correction (``loopgt.pipelines.correct``) takes the place of rule 2
    for a result whose claim is sealed or frozen, whose prose alone,
    ``claim.md`` and ``evidence.md``, the pull request changes, and whose
    ``review.md`` it leaves as it is (``corrections``). A later commit
    changes ``results/<id>/review_correction.md``, which ends
    with ``VERDICT: APPROVE``. The pull request adds to the result's record
    of runs a completed run of the Reviewer whose published prompt asked
    for that file. The seal, ``review.md`` and the claim's statement stay
    as they are.

A pull request that touches solutions (``loopgt.core.solutions``) and no
other result follows the rules of ``solution_rules`` in place of rules 1 to
3 and of the strict shape below: a solution is generated from its challenge
and checked by machines, so it has no review. What Solvers searched without
success, ``results/<id>/searched.json``, comes only with the solution that
a pull request adds (``solution_rules.searched_problems``).

A pull request that touches results must have a linear history, so that the
order of its commits is well defined. It must not change a domain's open
questions, ``domains/<d>/frontier.md``, or their register,
``domains/<d>/questions.json``: a claim does not edit the list it was chosen
from, and a survey writes those files, in a pull request of its own
(``loopgt.pipelines.survey``). The one exception is ``seal-solutions``,
under the owner's rules: it retires the questions that the solutions it
seals settle, and changes nothing else of them
(``retirements``). Nor does it change a challenge
(``challenge_drafts``).

Any pull request that changes a register keeps every id and number it held:
it may add questions, change titles and retire questions, and the ids and
numbers stay unique across all domains (``questions``). A question that it
answers by a solution is one that solution settles
(``retirements.answer_problems``). Every question of a
``frontier.md`` it changes must be open in the register, and every open one
listed. Under the strict rules, such a pull request changes nothing but one
domain's ``frontier.md``, its register, its record of runs, the agent's
review of its open questions, ``frontier_review_agent.md``, and the statement
of a question that it lists (``statement_rules``): a survey, or a literature
finding that retires a question as ``known`` (``agents/prompts/join.md``).
Under the strict rules, a pull request that changes challenges drafts one new
challenge and nothing else (``challenge_drafts``).

A pull request under the strict rules, which is every one that does not come
from a maintainer (``maintainers``), and that touches results carries a claim
through all of its review rounds, at most ``MAX_ROUNDS``. Each round is two
commits: the research, which contains no review file, then its review,
which changes ``review.md`` and nothing but review files and bookkeeping.
So the pull request has 2, 4, ... commits that alternate. It is complete
only at a final verdict: ``APPROVE``, whatever the grade, or the status
``rejected`` (after ``REJECT``, or when a candidate is dropped after
``REVISE``). A later round is delivered by pushing its two commits to the
same branch. Such a pull request also:

*   changes Lean files only inside its own claims, the claims whose
    ``results/<id>/`` it changes: their statement files and the files in
    their folders. Shared files such as ``Proofs.lean`` and ``Lemmas/`` are
    out of bounds, so that two open claims never edit the same file;
*   declares the theorem and the statement of a claim it adds in the
    claim's namespace, ``scaffold.claim_namespace``, so that two claims
    never share a name. A claim it adds has that namespace to itself: its
    name gives no other claim's, as ``x_`` beside ``x`` would, whose Lean
    files would then count as its own.

That the review was written by a different run than the research is
checked by the ledger (``python -m loopgt status``), from the
fields ``research_run`` and ``review_run`` of ``result.json``. In the pull
request of a paper the ledger and ``freeze check`` also read the last commit
of every stage (``stages``).

Usage::

    python -m ci.gate.review_gate --root <pull request tree> \\
      --base B --head H [--branch x] [--author login]
"""

import argparse
from collections.abc import Callable, Sequence
import dataclasses
import json
import pathlib
import re
import sys

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import run_files
from loopgt.records import scaffold
from loopgt.records import sources
from loopgt.records import unit_runs
from ci.gate import challenge_drafts
from ci.gate import corrections
from ci.gate import maintainers
from ci.gate import retirements
from ci.gate import seal_checks
from ci.gate import solution_rules
from ci.gate import source_records
from ci.gate import stages
from ci.gate import statement_rules
from ci import git

VERDICTS = (seal.APPROVE, seal.REVISE, 'REJECT')
REVIEW_FILE = 'review.md'
RECORD_FILE = 'result.json'
BOOKKEEPING_FILES = frozenset({'summary.md', 'runs.json'})
BOOKKEEPING_FIELDS = frozenset({
    'status', 'review_verdict', 'review_significance', 'human_signoff',
    'review_run', 'unverified_sources'
})
MAX_ROUNDS = 5
REJECTED = 'rejected'

REVIEW = 'review'
BOOKKEEPING = 'bookkeeping'
REVIEWED = 'reviewed'
PROOF = 'proof'
OTHER = 'other'

_APPROVING_STATUSES = frozenset({'verified', 'approved', 'accepted'})
_SUBSTANTIVE_STATUSES = frozenset({'approved', 'accepted'})
_APPROVED = 'approved'
_CLAIM_LEAN = re.compile(r'lean/.+/Claims/([A-Z][A-Za-z0-9]*)(?:/.+)?\.lean')
_CLAIM_FOLDER = re.compile(r'lean/.+/Claims/[A-Z][A-Za-z0-9]*/.+')
RUNS_NOTE = seal_checks.RUNS_NOTE
# Checks that a seal records an approving review that is present.
check_seal = seal_checks.check_seal


@dataclasses.dataclass(frozen=True)
class Change:
    """One file changed by one commit.

    Attributes:
        index: Position of the commit in the pull request, from 0.
        commit: The commit hash.
        path: The changed file.
        result_id: The result the file belongs to, or None.
        kind: ``review``, ``bookkeeping``, ``reviewed``, ``proof`` or
            ``other``.
    """
    index: int
    commit: str
    path: str
    result_id: str | None
    kind: str


@dataclasses.dataclass
class Report:
    """What the gate found."""
    problems: list[str] = dataclasses.field(default_factory=list)
    notes: list[str] = dataclasses.field(default_factory=list)


def _snake_case(camel: str) -> str:
    return re.sub(r'(?<!^)(?=[A-Z])', '_', camel).lower()


def claim_lean_files(root: pathlib.Path,
                     revisions: Sequence[str]) -> dict[str, str]:
    """Maps the statement file of every claim to the claim's id.

    Args:
        root: Any directory inside the repository.
        revisions: The revisions whose claims to include.

    Returns:
        A mapping from ``lean/.../Claims/<Id>.lean`` to ``<id>``. The
        claim's folder is that path without ``.lean``.
    """
    mapping = {}
    for revision in revisions:
        for path in git.files_at(root, revision, paths.DOMAINS_DIR):
            parts = path.split('/')
            if (len(parts) != 4 or parts[2] != domains.CLAIMS_DIR or
                    not parts[3].endswith('.json')):
                continue
            manifest = git.show(
                root, revision,
                f'{paths.DOMAINS_DIR}/{parts[1]}/{domains.MANIFEST_NAME}')
            try:
                module = json.loads(manifest or b'')['lean_module']
            except (ValueError, KeyError, TypeError):
                continue
            claim = parts[3][:-len('.json')]
            lean_dir = f'{paths.LEAN_DIR}/{module.replace(".", "/")}'
            mapping[f'{lean_dir}/Claims/{scaffold.camel_case(claim)}.lean'] = (
                claim)
    return mapping


def claim_of_lean(path: str, claim_lean: dict[str, str]) -> str | None:
    """Returns the claim whose statement file or folder holds a Lean path.

    Args:
        path: A path relative to the repository root.
        claim_lean: The mapping returned by ``claim_lean_files``.

    Returns:
        The claim's id, or None if the path is not one of a known claim.
    """
    if path in claim_lean:
        return claim_lean[path]
    for statement_file, claim in claim_lean.items():
        if path.startswith(statement_file[:-len('.lean')] + '/'):
            return claim
    return None


def result_of(path: str, claim_lean: dict[str, str]) -> str | None:
    """Returns the id of the result a path belongs to, or None.

    Args:
        path: A path relative to the repository root.
        claim_lean: The mapping returned by ``claim_lean_files``.
    """
    parts = path.split('/')
    if parts[0] == paths.RESULTS_DIR and len(parts) >= 3:
        return parts[1]
    if (parts[0] == paths.DOMAINS_DIR and len(parts) == 4 and
            parts[2] == domains.CLAIMS_DIR and parts[3].endswith('.json')):
        return parts[3][:-len('.json')]
    claim = claim_of_lean(path, claim_lean)
    if claim is not None:
        return claim
    match = _CLAIM_LEAN.fullmatch(path)
    return _snake_case(match.group(1)) if match else None


def _bookkeeping_only(root: pathlib.Path, commit: str, path: str) -> bool:
    """Whether a commit changes only bookkeeping fields of a record."""
    before = git.show(root, f'{commit}^', path)
    after = git.show(root, commit, path)
    if before is None or after is None:
        return False
    try:
        old = json.loads(before)
        new = json.loads(after)
    except ValueError:
        return False
    if not isinstance(old, dict) or not isinstance(new, dict):
        return False
    return _without_bookkeeping(old) == _without_bookkeeping(new)


def _appends_unread(root: pathlib.Path, commit: str, path: str) -> bool:
    """Whether a commit only appends unread sources to the records."""
    before = git.show(root, f'{commit}^', path)
    after = git.show(root, commit, path)
    if before is None or after is None:
        return False
    try:
        return sources.appends_unread(
            sources.parse(before.decode('utf-8', 'replace')),
            sources.parse(after.decode('utf-8', 'replace')))
    except sources.SourcesError:
        return False


def _without_bookkeeping(record: dict) -> dict:
    return {
        key: value
        for key, value in record.items()
        if key not in BOOKKEEPING_FIELDS
    }


def classify(root: pathlib.Path, commit: str, path: str,
             result_id: str | None) -> str:
    """Says what role a changed file plays for its result.

    Args:
        root: Any directory inside the repository.
        commit: The commit that changes the file.
        path: The changed file.
        result_id: The result the file belongs to, or None.

    Returns:
        ``review``, ``bookkeeping``, ``reviewed``, ``proof`` or ``other``.
    """
    if result_id is None:
        return OTHER
    if _CLAIM_FOLDER.fullmatch(path):
        return PROOF
    prefix = f'{paths.RESULTS_DIR}/{result_id}/'
    name = path[len(prefix):] if path.startswith(prefix) else ''
    published = run_files.locate(path)
    if published is not None and not published.problem:
        return BOOKKEEPING
    if not name or '/' in name:
        return REVIEWED
    if name == REVIEW_FILE or (name.startswith('review_') and
                               name.endswith('.md')):
        return REVIEW
    if name in BOOKKEEPING_FILES:
        return BOOKKEEPING
    if name == RECORD_FILE and _bookkeeping_only(root, commit, path):
        return BOOKKEEPING
    if name == sources.FILE_NAME and _appends_unread(root, commit, path):
        return BOOKKEEPING
    return REVIEWED


def collect_changes(root: pathlib.Path, commits: Sequence[str],
                    claim_lean: dict[str, str]) -> list[Change]:
    """Classifies every file changed by every commit, oldest first."""
    changes = []
    for index, commit in enumerate(commits):
        for path in git.changed_in_commit(root, commit):
            result_id = result_of(path, claim_lean)
            changes.append(
                Change(index, commit, path, result_id,
                       classify(root, commit, path, result_id)))
    return changes


def _check_result(root: pathlib.Path,
                  result_id: str,
                  changes: Sequence[Change],
                  report: Report,
                  base: str | None = None) -> None:
    """Applies rules 1 to 3 and 6 of the module docstring to one result."""
    result_dir = root / paths.RESULTS_DIR / result_id
    review_path = f'{paths.RESULTS_DIR}/{result_id}/{REVIEW_FILE}'
    claim_paths = [
        change.path
        for change in changes
        if not change.path.startswith(f'{paths.RESULTS_DIR}/')
    ]
    if not result_dir.is_dir() and not any(
        (root / path).is_file() for path in claim_paths):
        report.notes.append(f'{result_id}: deleted by this pull request')
        return
    verdict = seal.verdict(root / review_path)
    grade = ledger.significance(root / review_path)
    if not (root / review_path).is_file():
        report.problems.append(f'{result_id}: {review_path} is missing')
    elif verdict not in VERDICTS or grade not in ledger.GRADES:
        report.problems.append(
            f'{result_id}: {review_path} must end with the two lines '
            f'"SIGNIFICANCE: {" | ".join(ledger.GRADES)}" and '
            f'"VERDICT: {" | ".join(VERDICTS)}" (found: '
            f'{grade or "no significance line"}, '
            f'{verdict or "no verdict line"}). A review without the '
            'significance line was written under an earlier rubric and '
            'needs a new review (docs/review_modes.md)')
    reviewed = [change for change in changes if change.kind == REVIEWED]
    reviews = [change for change in changes if change.path == review_path]
    if reviewed:
        last = max(reviewed, key=lambda change: change.index)
        if (not reviews and base is not None and corrections.is_correction(
                result_id, [change.path for change in reviewed]) and
                corrections.settled(root, result_id)):
            report.problems.extend(
                corrections.problems(
                    root, base, result_id,
                    [(change.index, change.path) for change in reviewed], [
                        change.index
                        for change in changes
                        if change.path.endswith(f'/{corrections.FILE}')
                    ]))
        elif not reviews or max(
                change.index for change in reviews) <= last.index:
            report.problems.append(
                f'{result_id}: {review_path} must be changed in a later '
                f'commit than the last change to the result it reviews '
                f'({last.path} in commit {last.commit[:12]})')
    record_path = result_dir / RECORD_FILE
    if not record_path.is_file():
        return
    try:
        record = json.loads(record_path.read_text(encoding='utf-8'))
    except ValueError:
        return  # `status` reports unreadable records.
    if isinstance(record, dict):
        _check_record(result_id, record, verdict, grade, report)


def _check_record(result_id: str, record: dict, verdict: str | None,
                  grade: str | None, report: Report) -> None:
    """Applies rule 3: the record agrees with the verdict and the grade."""
    review_path = f'{paths.RESULTS_DIR}/{result_id}/{REVIEW_FILE}'
    status = record.get('status')
    if status in _APPROVING_STATUSES and verdict != seal.APPROVE:
        report.problems.append(
            f'{result_id}: status "{status}" needs '
            f'"VERDICT: {seal.APPROVE}" in {review_path} (found: {verdict})')
    if status in _SUBSTANTIVE_STATUSES and grade != ledger.SUBSTANTIVE:
        report.problems.append(
            f'{result_id}: status "{status}" needs '
            f'"SIGNIFICANCE: {ledger.SUBSTANTIVE}" in {review_path} (found: '
            f'{grade})')
    recorded = record.get('review_verdict')
    if recorded is not None and recorded != verdict:
        report.problems.append(
            f'{result_id}: result.json says review_verdict "{recorded}" but '
            f'{review_path} says "{verdict}"')
    recorded_grade = record.get('review_significance')
    if ((recorded is not None or recorded_grade is not None) and
            recorded_grade != grade):
        report.problems.append(
            f'{result_id}: result.json says review_significance '
            f'"{recorded_grade}" but {review_path} says "{grade}"')


def second_review_problems(root: pathlib.Path, result_id: str, unit_name: str,
                           entry: dict) -> list[str]:
    """Checks the second review of a claim raised to ``approved`` (rule 3).

    Args:
        root: The pull request's tree.
        result_id: The result.
        unit_name: Its claim unit, ``<domain>:<claim>``.
        entry: The claim's seal in ``sealed.lock``.

    Returns:
        One message per problem.
    """
    name = f'{paths.RESULTS_DIR}/{result_id}/{ledger.SECOND_REVIEW_NAME}'
    where = f'{result_id}: the status "approved"'
    path = root / name
    if not path.is_file():
        return [
            f'{where} needs a second review by another model, {name} '
            '(docs/review_modes.md, "Second review")'
        ]
    problems = []
    if (seal.verdict(path) != seal.APPROVE or
            ledger.significance(path) != ledger.SUBSTANTIVE):
        problems.append(f'{where} needs {name} to end with "SIGNIFICANCE: '
                        f'{ledger.SUBSTANTIVE}" and "VERDICT: {seal.APPROVE}" '
                        f'(found: {ledger.significance(path)}, '
                        f'{seal.verdict(path)})')
    first_id = str(_mapping(entry, 'review').get('run_id'))
    reader = seal_checks.published_reader(root, unit_name)
    digest = freeze.digest(path)
    left = _second_run(root, result_id, reader, first_id, digest)
    if left is None:
        return problems + [
            f'{where}: no run published in '
            f'{run_files.directory(f"{paths.RESULTS_DIR}/{result_id}")}/ left '
            f'{name}; the second review comes with the published record of '
            'its run'
        ]
    run_id, run = left
    problems += [
        f'{where}: second review: {problem}'
        for problem in seal.content_review_problems(
            root, seal.parse_unit(unit_name), run_id, run,
            _mapping(entry, 'files'), _mapping(entry, 'imports'), digest)
    ]
    first = reader(first_id) or _mapping(entry, 'review')
    if unit_runs.same_model(first, run.get('backend'), unit_runs.model_of(run)):
        problems.append(
            f'{where}: the second review run {run_id} ran on '
            f'{run.get("backend")} with {unit_runs.model_of(run)}, and the '
            f'review run {first_id} on {first.get("backend")} with '
            f'{unit_runs.model_of(first)}: a second review is by another '
            'model')
    return problems


def _mapping(entry: dict, key: str) -> dict:
    """A field of a seal entry that is a mapping, or an empty one."""
    found = entry.get(key)
    return found if isinstance(found, dict) else {}


def _second_run(root: pathlib.Path, result_id: str,
                reader: Callable[[str], dict | None], first_id: str,
                digest: str) -> tuple[str, dict] | None:
    """Finds the published run, other than the seal's review run, that left
    the second review with this digest."""
    for run_id in run_files.published(root, f'{paths.RESULTS_DIR}/{result_id}'):
        record = reader(run_id) if run_id != first_id else None
        if record is not None and record.get('review_sha256') == digest:
            return run_id, record
    return None


def _check_second_review(root: pathlib.Path, base: str, result_id: str,
                         report: Report) -> None:
    """Applies rule 3 to a record that the pull request raises to
    ``approved``."""
    path = f'{paths.RESULTS_DIR}/{result_id}/{RECORD_FILE}'
    try:
        record = json.loads((root / path).read_text(encoding='utf-8'))
        before = json.loads(git.show(root, base, path) or b'{}')
    except (OSError, ValueError):
        return  # `status` reports unreadable records.
    if (not isinstance(record, dict) or record.get('status') != _APPROVED or
            isinstance(before, dict) and before.get('status') == _APPROVED):
        return
    unit_name = f'{record.get("domain")}:{result_id}'
    try:
        entry = freeze.read_lock(root).units.get(unit_name)
    except ValueError:
        return  # The lock rules report it.
    if isinstance(entry, dict):  # The ledger refuses an approved draft.
        report.problems.extend(
            second_review_problems(root, result_id, unit_name, entry))


def _check_strict_shape(commits: Sequence[str], changes: Sequence[Change],
                        report: Report) -> None:
    """Strict rules: a research commit and a review commit per round."""
    count = len(commits)
    if count % 2 or not 2 <= count <= 2 * MAX_ROUNDS:
        report.problems.append(
            'under the strict rules a pull request that touches results '
            'consists of two commits per review round, the research and then '
            f'its review, for at most {MAX_ROUNDS} rounds; found {count} '
            'commits')
        return
    for change in changes:
        round_number = change.index // 2 + 1
        if change.index % 2 == 0 and change.kind == REVIEW:
            report.problems.append(
                f'the research commit of round {round_number} must not '
                f'contain review files: {change.path}')
        if change.index % 2 == 1 and change.kind not in (REVIEW, BOOKKEEPING):
            report.problems.append(
                f'the review commit of round {round_number} may change only '
                'review files, summary.md, runs.json and the bookkeeping '
                'fields of result.json, and append unread sources to '
                f'{sources.FILE_NAME}: {change.path}')
    for index in range(1, count, 2):
        if not any(change.index == index and change.path.endswith(
            (f'/{REVIEW_FILE}',
             f'/{corrections.FILE}')) and change.kind == REVIEW
                   for change in changes):
            report.problems.append(
                f'the review commit of round {index // 2 + 1} '
                f'({commits[index][:12]}) does not change any {REVIEW_FILE}, '
                f'or a {corrections.FILE} (rule 6)')


def _check_strict_lean(changed: Sequence[str], claim_lean: dict[str, str],
                       report: Report) -> None:
    """Strict rules: Lean files change only inside the pull request's claims."""
    own = {
        path.split('/')[1]
        for path in changed
        if path.startswith(f'{paths.RESULTS_DIR}/') and path.count('/') >= 2
    }
    for path in changed:
        if (path.startswith(f'{paths.LEAN_DIR}/') and
                claim_of_lean(path, claim_lean) not in own):
            report.problems.append(
                f'{path}: under the strict rules a pull request that touches '
                'results may change Lean files only inside its own claims: '
                'the statement file Claims/<Claim>.lean and the folder '
                'Claims/<Claim>/ of a claim whose results/<id>/ it changes '
                '(docs/domain_packs.md)')


def _new_claim(root: pathlib.Path, base: str,
               path: str) -> tuple[str, str] | None:
    """Returns (domain, claim) if ``path`` is a claim file new at head."""
    parts = path.split('/')
    if (len(parts) != 4 or parts[0] != paths.DOMAINS_DIR or
            parts[2] != domains.CLAIMS_DIR or not parts[3].endswith('.json')):
        return None
    if git.show(root, base, path) is not None or not (root / path).is_file():
        return None
    return parts[1], parts[3][:-len('.json')]


def _check_strict_names(root: pathlib.Path, base: str, changed: Sequence[str],
                        report: Report) -> None:
    """Strict rules: an added claim is declared in the claim's namespace,
    which is no other claim's."""
    for path in changed:
        new_claim = _new_claim(root, base, path)
        if new_claim is None:
            continue
        namespace = scaffold.claim_namespace(*new_claim)
        domain, name = new_claim
        same = [
            other for other in domains.claim_ids(root / paths.DOMAINS_DIR /
                                                 domain) if other != name and
            scaffold.camel_case(other) == scaffold.camel_case(name)
        ]
        if same:
            report.problems.append(
                f'{path}: the name of a new claim gives the namespace and the '
                f'Lean files of the claim "{same[0]}" ({namespace}); choose a '
                'name that differs from it by more than underscores')
        try:
            claim = json.loads((root / path).read_text(encoding='utf-8'))
        except ValueError:
            claim = None
        if not isinstance(claim, dict):
            report.problems.append(f'{path}: not a JSON object')
            continue
        for key in ('theorem', 'statement'):
            name = claim.get(key)
            if key == 'theorem' and name is None and 'certificate' in claim:
                continue  # A solution with a certificate names no theorem.
            if not isinstance(name,
                              str) or not name.startswith(namespace + '.'):
                report.problems.append(
                    f'{path}: the {key} "{name}" of a new claim must be '
                    f'declared in the claim\'s namespace {namespace} '
                    '(docs/domain_packs.md)')


def _check_final(root: pathlib.Path, result_id: str, report: Report) -> None:
    """Strict rules: a pull request is complete only at a final verdict."""
    result_dir = root / paths.RESULTS_DIR / result_id
    verdict = seal.verdict(result_dir / REVIEW_FILE)
    try:
        record = json.loads((result_dir / RECORD_FILE).read_text('utf-8'))
    except (OSError, ValueError):
        return  # Reported elsewhere, or a deleted result.
    status = record.get('status') if isinstance(record, dict) else None
    if verdict in (seal.REVISE, 'REJECT') and status != REJECTED:
        report.problems.append(
            f'{result_id}: the last verdict is {verdict} and the status is '
            f'"{status}", so the claim is still under review. Push its next '
            'round to this pull request, or set the status to '
            f'"{REJECTED}" to drop it')


def _check_frontier(changed: Sequence[str], report: Report) -> None:
    """A pull request that touches results leaves the open questions and
    the challenges alone."""
    for path in changed:
        if (frontier.is_frontier(path) or frontier.is_review(path) or
                questions.is_register(path)):
            report.problems.append(
                f'{path}: a pull request that touches a result must not '
                'change a domain\'s open questions. Only a survey writes '
                'them, in a pull request of its own (auto-research --survey, '
                'docs/agents.md)')
        elif challenge_drafts.belongs_to_challenges(path):
            report.problems.append(
                f'{path}: a pull request that touches a result must not '
                'change a challenge. A challenge is drafted in a pull request '
                'of its own (docs/domain_packs.md, "Challenges")')


def _check_questions(root: pathlib.Path, base: str, changed: Sequence[str],
                     report: Report) -> None:
    """Keeps the ids and numbers of the open questions for good."""
    domains_changed = sorted({
        path.split('/')[1]
        for path in changed
        if frontier.is_frontier(path) or questions.is_register(path)
    })
    if not domains_changed:
        return
    try:
        registers = questions.all_registers(root)
    except questions.QuestionsError as error:
        report.problems.append(f'a register of open questions: {error}')
        return
    for domain in domains_changed:
        name = questions.path(domain)
        try:
            before = questions.parse(git.show(root, base, name))
        except questions.QuestionsError as error:
            before = {}
            report.notes.append(f'{name} could not be read at the base: '
                                f'{error}')
        after = registers.get(domain, {})
        file = root / frontier.path(domain)
        text = file.read_text(encoding='utf-8') if file.is_file() else ''
        found = (questions.changes(before, after) + questions.problems(after) +
                 questions.mismatches(text, after, complete=True))
        report.problems.extend(f'{name}: {problem}' for problem in found)
        report.problems.extend(
            retirements.answer_problems(root, domain, before, after))
    report.problems.extend(questions.collisions(registers))


def _check_strict_questions(changed: Sequence[str], report: Report) -> None:
    """Under the strict rules, open questions change in a pull request of their
    own."""
    domains_changed = sorted({
        path.split('/')[1] for path in changed if frontier.is_frontier(path) or
        frontier.is_review(path) or questions.is_register(path)
    })
    if not domains_changed:
        return
    if len(domains_changed) > 1:
        report.problems.append(
            'a pull request that changes open questions changes those of one '
            f'domain, not of {", ".join(domains_changed)}')
        return
    domain = domains_changed[0]
    allowed = {
        frontier.path(domain),
        frontier.review_path(domain),
        questions.path(domain),
        f'{paths.DOMAINS_DIR}/{domain}/{unit_runs.FILE_NAME}',
    }
    records = run_files.directory(f'{paths.DOMAINS_DIR}/{domain}') + '/'
    for path in sorted(set(changed) - allowed):
        if path.startswith(records) or statement_rules.kept_by(path, domain):
            continue
        report.problems.append(
            f'{path}: a pull request that changes the open questions of '
            f'{domain} changes nothing but {frontier.path(domain)}, '
            f'{questions.path(domain)}, {frontier.review_path(domain)}, its '
            'record of runs, the published files of its runs and the '
            'statement of a question that it lists')


def _check_seals(root: pathlib.Path, base: str, touched: set[str],
                 report: Report) -> None:
    """Applies rules 4 and 5 of the module docstring (``seal_checks``)."""
    found = seal_checks.check(root, base, touched)
    report.problems.extend(found.problems)
    report.notes.extend(found.notes)


def _check_linear(root: pathlib.Path, commits: Sequence[str], report: Report,
                  unnamed: str) -> bool:
    """A pull request that touches results has a linear history.

    Args:
        root: A work tree of the pull request's head commit.
        commits: Its commits.
        report: Where a problem goes.
        unnamed: As for ``check``.

    Returns:
        Whether it has one.
    """
    merges = [commit for commit in commits if git.is_merge(root, commit)]
    if unnamed and merges:
        report.problems.append(
            f'the merge commit {unnamed[:12]} is no stage, so the results '
            'that it brings cannot be read commit by commit; Protected files '
            'says what is wrong with it')
    elif merges:
        report.problems.append(
            'a pull request that touches results must have a linear '
            f'history; rebase instead of merging (merge commit '
            f'{merges[0][:12]})')
    return not merges


def _check_changes(root: pathlib.Path, revisions: tuple[str, str],
                   result_id: str, changes: Sequence[Change],
                   changed: Sequence[str], report: Report) -> None:
    """Checks what a pull request does to one result.

    Args:
        root: A work tree of the pull request's head commit.
        revisions: The commit it started from, and its head commit.
        result_id: The result.
        changes: The changes of all its commits (``collect_changes``).
        changed: The paths of the result that differ between the revisions.
        report: Where the problems go.
    """
    own = [change for change in changes if change.result_id == result_id]
    added = source_records.sealed_result(root, *revisions, result_id, changed)
    if added is not None:
        report.problems.extend(added.problems)
        own = [change for change in own if change.path not in added.paths]
    _check_result(root, result_id, own, report, revisions[0])


def check(root: pathlib.Path,
          base: str,
          head: str,
          strict: bool = False,
          unnamed: str = '') -> Report:
    """Runs the gate on a pull request.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.
        strict: Whether the pull request gets the strict rules.
        unnamed: In the pull request of a paper, the merge commit that the
            commits are what brings, if it is no stage
            (``stages.Segment.commit``): its history is not linear, and the
            report says why in the words of a paper.

    Returns:
        The problems, which make the gate fail, and notes for the reader.
    """
    report = Report()
    commits = git.commits(root, base, head)
    claim_lean = claim_lean_files(root, (base, head))
    changed = git.changed_between(root, base, head)
    touched = {
        result_id
        for result_id in (result_of(path, claim_lean) for path in changed)
        if result_id is not None
    }
    _check_questions(root, base, changed, report)
    if strict:
        report.problems.extend(statement_rules.problems(root, base, changed))
    report.problems.extend(
        solution_rules.searched_problems(root, base, head, changed))
    if not touched:
        report.notes.append('This pull request touches no result.')
        if strict:
            _check_strict_questions(changed, report)
            report.problems.extend(
                challenge_drafts.check_strict(root, base, changed))
        _check_seals(root, base, touched, report)
        return report
    solved = sorted(result_id for result_id in touched
                    if solution_rules.solution_at(root, head, result_id))
    # The challenge of a reduction's new hypothesis, which solution_rules
    # checks, is the one challenge that such a pull request may add.
    hypotheses = solution_rules.hypothesis_files(root, base, head, solved)
    retiring = retirements.sealed(root, base, head, solved, strict)
    report.problems.extend(retirements.problems(root, base, head, retiring))
    _check_frontier([
        path for path in changed
        if path not in hypotheses and not retirements.checked(path, retiring)
    ], report)
    if solved:
        if set(solved) != touched:
            report.problems.append(
                'a pull request that touches solutions touches no other '
                'result: ' + ', '.join(sorted(touched - set(solved))))
        report.problems.extend(
            solution_rules.check(root, base, head, solved, changed, strict))
        if strict:
            _check_strict_lean(
                [path for path in changed if path not in hypotheses],
                claim_lean, report)
            _check_strict_names(root, base, changed, report)
        _check_seals(root, base, touched, report)
        return report
    if not _check_linear(root, commits, report, unnamed):
        return report
    changes = collect_changes(root, commits, claim_lean)
    for result_id in sorted(touched):
        _check_changes(root, (base, head), result_id, changes, [
            path for path in changed if result_of(path, claim_lean) == result_id
        ], report)
        _check_second_review(root, base, result_id, report)
    if strict:
        _check_strict_shape(commits, changes, report)
        _check_strict_lean(changed, claim_lean, report)
        _check_strict_names(root, base, changed, report)
        for result_id in sorted(touched):
            _check_final(root, result_id, report)
    _check_seals(root, base, touched, report)
    return report


def _ledger_problems(tree: pathlib.Path) -> list[str]:
    """Returns what the ledger says of the results in a stage's tree.

    ``status`` reads the last commit of a pull request. In the pull request
    of a paper that would let a stage write what only a later stage earns,
    for example the status ``approved`` on a claim that is still a draft
    (``stages``), or keep a status that a later stage makes stale. So the
    ledger's rules for results are also applied to the last commit of every
    stage, as ``status`` would apply them to the stage delivered alone.
    """
    results, problems = ledger.load_all(tree)
    for result in results:
        problems.extend(ledger.validate(tree, result))
    return problems


def _freeze_problems(tree: pathlib.Path) -> list[str]:
    """Returns what ``freeze check`` says of a stage's tree.

    The gate runs ``freeze check`` on the last commit of a pull request.
    In the pull request of a paper a stage could change a protected file
    that a later stage restores, so the check also reads the last commit of
    every stage.
    """
    try:
        found = freeze.check(tree)
    except (OSError, ValueError) as error:
        found = [f'{freeze.LOCK_NAME} cannot be read: {error}']
    return [f'freeze check: {problem}' for problem in found]


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.review_gate')
    parser.add_argument('--root', default='.', help='pull request tree')
    parser.add_argument('--base', required=True, help='merge base commit')
    parser.add_argument('--head', required=True, help='head commit')
    parser.add_argument('--branch', default='')
    parser.add_argument('--author', default='')
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    lines, failed = [], False
    try:
        rules = maintainers.rules(args.branch, args.author, maintainers.load())
        for segment in stages.split(root, args.base, args.head, rules):
            # The checks read the files of the segment's last commit.
            with stages.tree(root, segment, args.head) as tree:
                report = check(
                    tree, segment.base, segment.head, segment.rules.strict,
                    segment.commit if segment.kind == stages.UNMARKED else '')
                if segment.kind:
                    report.problems.extend(_ledger_problems(tree))
                    report.problems.extend(_freeze_problems(tree))
            lines.append(f'{segment.heading}Result reviews of a pull request '
                         f'under {segment.rules}.')
            lines.extend(f'note: {note}' for note in report.notes)
            lines.extend(f'FAIL: {problem}' for problem in report.problems)
            lines.append(f'{len(report.problems)} problem(s)' if report.
                         problems else 'result reviews OK')
            failed = failed or bool(report.problems)
    except (git.GitError, maintainers.MaintainersError) as error:
        print(f'error: {error}')
        return 2
    print('\n'.join(lines))
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
