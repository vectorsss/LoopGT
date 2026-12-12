"""Result ledger: one record per candidate result.

Each result lives in ``results/<id>/`` with a ``result.json`` record next to
its claim, evidence and review files. The ledger validates the records and
renders the index of the results, ``results/README.md``, so the state of the
project is never scattered over notes and branches.

Record format::

    {
      "id": "<directory name>",
      "title": "<heading, optional>",
      "domain": "<domain pack name>",
      "result_class": "property | bound | complexity | construction",
      "claim": "<one sentence>",
      "trust_level": "L1 | L2 | L3 | L4 | L5 | I",
      "status": "candidate | evidence | verified | approved | accepted
                 | rejected",
      "lean_theorem": "<fully qualified name or null>",
      "certificates": ["<path relative to the repository root>", ...],
      "review_verdict": "APPROVE | REVISE | REJECT | null",
      "review_significance": "SUBSTANTIVE | INCREMENTAL | KNOWN | null",
      "human_signoff": "<name and date, or null>",
      "research_run": "<run id or null>",
      "review_run": "<run id or null>",
      "unverified_sources": ["<citation>", ...]
    }

Status meanings: ``candidate`` is unverified; ``evidence`` is a numerical
observation that is not claimed as a theorem; ``verified`` is a claim that
the Reviewer found sound (``APPROVE``, any grade), that was sealed or frozen
afterwards and that passed the non-LLM verifier against the protected
statement; ``approved`` is also graded ``SUBSTANTIVE``; ``accepted`` also
has a human sign-off. A solution of a challenge (``solutions``) is
``verified`` without a review once ``seal.seal_derived`` has sealed it,
which the audit (trust level ``L1``) or the checker of its certificate
(``L4``) had to confirm; ``approved`` still needs the Reviewer and the grade
``SUBSTANTIVE``.

A result's certificates live in its own directory, ``results/<id>/``, so
that a domain's fixtures, which its checkers must accept, cannot pass for
the certificates of a result.

``lean_theorem`` is the theorem that the result's claim names
(``domains/<d>/claims/<id>.json``), by its full name, where the result has
such a claim; a record that names another one is refused.

``title`` is the heading under which the result is shown: one line of at most
``MAX_TITLE`` characters, with no final period (``title_problem``). It may be
left out, and then the id stands in for it (``Result.heading``).

Informal results
================

A result at the trust level ``I`` is a proof in natural language of what a
sealed challenge asks, which agents checked and Lean did not
(``loopgt.records.informal``). Its record names the challenge, the side and
the value in the key ``informal_of``, it has no claim unit, and its status is
``candidate`` or ``rejected``: no status that says a check passed. What it is
beyond that, standing, proved in Lean since, contradicted by a solution, is
derived from the solutions of its challenge and never stored
(``informal.states``). The index shows, as its review level, the lower level
of its Setup and its challenge.

Verdict and grade
=================

A review makes two judgements (``agents/prompts/review_rubric.md``) and
ends with exactly two lines::

    SIGNIFICANCE: SUBSTANTIVE | INCREMENTAL | KNOWN
    VERDICT: APPROVE | REVISE | REJECT

``review_verdict`` and ``review_significance`` copy them. The verdict
decides whether the claim may be sealed, the grade how far its status can
go: a sound claim graded ``INCREMENTAL`` or ``KNOWN`` stops at
``verified``. A review that ends without the grade was written under an
earlier rubric; the claim needs a new review (``docs/review_modes.md``).

Runs and sources
================

``research_run`` is the run that produced the version under review,
normally the Researcher's, and ``review_run`` the Reviewer run that wrote
the current ``review.md``. Both are run ids
(``<stamp>-<role>-<backend>-<hex>``, ``runner``). Once a review exists the
ledger requires both, requires the review to come from the role
``reviewer`` and the research from any other role, and requires the review
to have started no earlier than the research. If the claim is sealed, the
seal must name the same review run. The ledger cannot see ``runs/``, which
is not committed, so it checks consistency, not that the runs happened;
for a sealed claim ``seal`` did check the run record.

``unverified_sources`` is what the Reviewer of record could not read in full,
whatever a source record says of its writer's reading. The Researcher starts
it with what it could not read itself; recording a review replaces it
(``claim_review``). ``approved`` allows entries; ``accepted`` requires the
list to be empty, so a human has read or dismissed every one of them. If the
result has source records (``sources``), each entry must match one.

Review level
============

A record does not state how well its specification was reviewed. The ledger
computes that from the repository (``seal.result_level``): ``human`` if the
Setup and the claim are frozen by a human, ``agent`` if they are sealed
after an agent review, ``draft`` otherwise. The level is shown in the index
and limits the status:

* nothing is ``verified`` against a draft specification, because a draft
  can still be changed to fit the proof, and nothing is ``verified``
  without a claim unit of its own, because the seal or the freeze of that
  unit is what fixes the statement the Reviewer approved;
* nothing is ``verified``, ``approved`` or ``accepted`` on a specification
  that is *stale* (``seal.result_stale``): one of its units was sealed on
  files that it imports and that changed since, or a solution relies on a
  calibration that no longer counts. The message gives each reason; the
  status goes back to ``candidate``, or what changed is reviewed and sealed
  again;
* nothing is ``accepted`` below ``human``, so a result whose Setup no human
  has compared with the source is never presented as final.

The index
=========

``results/README.md`` is generated, never written by hand
(``render_index``). It has two tables:

* the models (``render_models``): one row per domain pack, by name, with
  its source, the review level of its Setup, how many of its calibration
  targets are recorded as proved and a link to its ``findings.md``;
* the results (``render_table``): one row per result, graded
  ``SUBSTANTIVE`` first, then ``INCREMENTAL``, ``KNOWN`` and ungraded, by id
  within a grade.

A Setup or a result that is stale shows ``stale`` and the first reason in
place of its review level, which is then ``draft``.

It is generated without Lean, so that the gate, which runs nothing from a
pull request, can generate it too. A target therefore counts as proved if
``calibration.md`` has its section, which the Prover commits with the proof
(``agents/prompts/prover.md``). That is a record, like ``result.json``: what
certifies a proof is the audit, which CI runs on every pull request.

Every claim pull request would change the index, so agent pull requests
leave it alone and two open claims never conflict on it. The owner's tools
regenerate it: ``status --write``, ``seal-claim`` in its seal commit and
``auto-setup`` when its seal changes a row (``update_index``).
``ci/gate/results_index.py`` compares it with what the packs and the records
generate.
"""

import dataclasses
import difflib
import json
import pathlib
import re

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import informal
from loopgt.records import sources

RECORD_NAME = 'result.json'
SUMMARY_NAME = 'summary.md'
# The second review of a claim graded SUBSTANTIVE, by another model, which
# ``seal-claim`` asks for before the status ``approved``
# (``loopgt.pipelines.second_review``).
SECOND_REVIEW_NAME = 'review_second.md'
INDEX_NAME = 'README.md'
# The index of the results, from the repository root (module docstring).
INDEX_PATH = f'{paths.RESULTS_DIR}/{INDEX_NAME}'
# Files of a domain pack that the index reads or links to.
CALIBRATION_NAME = 'calibration.md'
FINDINGS_NAME = 'findings.md'
SETUP_REVIEW_NAME = 'setup_review.md'

TRUST_LEVELS = ('L1', 'L2', 'L3', 'L4', 'L5', informal.TRUST_LEVEL)
STATUSES = ('candidate', 'evidence', 'verified', 'approved', 'accepted',
            'rejected')

_LEAN_LEVELS = frozenset({'L1', 'L3'})
_RUN_ID = re.compile(r'(\d{8}T\d{6}Z)-([a-z][a-z_]*)-(.+)-([0-9a-f]+)')
_REVIEWING_ROLES = frozenset(
    {seal.CLAIM_REVIEWER_ROLE, seal.SETUP_REVIEWER_ROLE})
# The statuses that say a check passed.
CHECKED_STATUSES = frozenset({'verified', 'approved', 'accepted'})
_SUBSTANTIVE_STATUSES = frozenset({'approved', 'accepted'})

SUBSTANTIVE = 'SUBSTANTIVE'
INCREMENTAL = 'INCREMENTAL'
KNOWN = 'KNOWN'
GRADES = (SUBSTANTIVE, INCREMENTAL, KNOWN)
# The key of a record that is its title, and the longest title.
TITLE = 'title'
MAX_TITLE = 90
_SIGNIFICANCE_PREFIX = 'SIGNIFICANCE:'


@dataclasses.dataclass(frozen=True)
class Result:
    """One ledger record. See the module docstring for the field meanings."""
    result_id: str
    domain: str
    result_class: str
    claim: str
    trust_level: str
    status: str
    lean_theorem: str | None = None
    certificates: tuple[str, ...] = ()
    review_verdict: str | None = None
    review_significance: str | None = None
    human_signoff: str | None = None
    research_run: str | None = None
    review_run: str | None = None
    unverified_sources: tuple[str, ...] = ()
    title: str | None = None
    informal_of: object = None

    @property
    def heading(self) -> str:
        """The title, or the id if the record has none."""
        return self.title or self.result_id


def _string_tuple(value: object) -> tuple[str, ...]:
    """Reads a list of strings; raises TypeError for anything else."""
    if not isinstance(value, list) or not all(
            isinstance(item, str) for item in value):
        raise TypeError(f'expected a list of strings, got {value!r}')
    return tuple(value)


def title_problem(title: object) -> str | None:
    """Says what is wrong with the title of a record.

    Args:
        title: The value of ``title``; None if the record has none.

    Returns:
        The problem, or None.
    """
    if title is None:
        return None
    if (not isinstance(title, str) or not title or
            title != ' '.join(title.split())):
        return f'{TITLE} must be one line of text, or left out'
    if len(title) > MAX_TITLE:
        return (f'{TITLE} has {len(title)} characters; at most {MAX_TITLE} '
                'are allowed')
    if title.endswith('.'):
        return f'{TITLE} must not end with a period'
    return None


def significance(path: pathlib.Path) -> str | None:
    """Reads the grade of a result review.

    Args:
        path: The review file.

    Returns:
        The word after ``SIGNIFICANCE:`` on the line just before the verdict
        line, ignoring blank lines, for example ``KNOWN``. None if the file
        is missing, has no verdict line, or has no such line before it.
    """
    if seal.verdict(path) is None:
        return None
    return significance_in(path.read_text(encoding='utf-8'))


def significance_in(text: str) -> str | None:
    """Reads the grade on the line before the last of a review's text, if
    it is there (``significance``)."""
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if len(lines) < 2 or not lines[-2].startswith(_SIGNIFICANCE_PREFIX):
        return None
    return lines[-2][len(_SIGNIFICANCE_PREFIX):].strip()


def load_all(root: pathlib.Path) -> tuple[list[Result], list[str]]:
    """Loads every ``results/*/result.json``.

    Args:
        root: Repository root.

    Returns:
        The parsed records and one message per unreadable record.
    """
    results = []
    problems = []
    base = root / paths.RESULTS_DIR
    for record in sorted(base.glob(f'*/{RECORD_NAME}')):
        try:
            raw = json.loads(record.read_text(encoding='utf-8'))
            results.append(
                Result(result_id=raw['id'],
                       domain=raw['domain'],
                       result_class=raw['result_class'],
                       claim=raw['claim'],
                       trust_level=raw['trust_level'],
                       status=raw['status'],
                       lean_theorem=raw.get('lean_theorem'),
                       certificates=tuple(raw.get('certificates', ())),
                       review_verdict=raw.get('review_verdict'),
                       review_significance=raw.get('review_significance'),
                       human_signoff=raw.get('human_signoff'),
                       research_run=raw.get('research_run'),
                       review_run=raw.get('review_run'),
                       unverified_sources=_string_tuple(
                           raw.get('unverified_sources', [])),
                       title=raw.get(TITLE),
                       informal_of=raw.get(informal.KEY)))
        except (json.JSONDecodeError, KeyError, TypeError) as error:
            problems.append(f'{record.relative_to(root)}: unreadable '
                            f'({type(error).__name__}: {error})')
            continue
        if raw['id'] != record.parent.name:
            problems.append(
                f'{record.relative_to(root)}: id does not match directory')
    return results, problems


def stale(root: pathlib.Path, unit_name: str) -> list[str]:
    """Says why a unit is stale (``seal.stale``), each reason once.

    The core gives a reason per file that a seal imports, so a unit that
    imports two files of a draft unit would name that unit twice. The
    ledger, ``levels`` and the site show each reason once.
    """
    return list(dict.fromkeys(seal.stale(root, unit_name)))


def result_stale(root: pathlib.Path, domain: str, result_id: str) -> list[str]:
    """Says why a result's specification is stale (``seal.result_stale``),
    each reason once (``stale``)."""
    return list(dict.fromkeys(seal.result_stale(root, domain, result_id)))


def _review_problems(root: pathlib.Path, result: Result) -> list[str]:
    """Checks the status against the review level of the specification."""
    review = seal.result_level(root, result.domain, result.result_id)
    claim = seal.level(root, f'{result.domain}:{result.result_id}')
    checked = result.status in CHECKED_STATUSES
    stale_reasons = (result_stale(root, result.domain, result.result_id)
                     if checked else [])
    problems = []
    if stale_reasons:
        problems.append(
            f'status "{result.status}" rests on a specification that is stale: '
            f'{"; ".join(stale_reasons)}. Set the status to "candidate", or '
            'review and seal again what changed (docs/review_modes.md)')
    elif checked and seal.DRAFT in (review, claim):
        problems.append(
            f'status "{result.status}" needs a sealed or frozen claim '
            f'{result.domain}:{result.result_id} on a sealed or frozen '
            'Setup, and everything its statement imports sealed or frozen; '
            'the Setup, the claim or an import is missing or still a draft')
    if result.status == 'accepted' and review != seal.HUMAN:
        problems.append(
            'status "accepted" needs a human-reviewed specification '
            f'(review level is "{review}")')
    return problems


def parse_run_id(run_id: str) -> tuple[str, str] | None:
    """Splits a run id into its start stamp and role, or returns None."""
    match = _RUN_ID.fullmatch(run_id)
    return (match.group(1), match.group(2)) if match else None


def _is_derived(root: pathlib.Path, result: Result) -> bool:
    """Whether the result's claim has a seal without a review."""
    try:
        entry = freeze.read_seals(root).get(
            f'{result.domain}:{result.result_id}')
    except ValueError:
        return False  # freeze check reports a malformed sealed.lock.
    return isinstance(entry, dict) and 'derived' in entry


def _grade_problems(result: Result, derived: bool = False) -> list[str]:
    """Checks the verdict and the grade against each other and the status.

    Args:
        result: The record.
        derived: Whether its claim has a derived seal (``seal_derived``),
            which makes ``verified`` need no review at ``L1``.
    """
    problems = []
    grade = result.review_significance
    if grade is not None and grade not in GRADES:
        problems.append(f'unknown review_significance "{grade}"')
    if result.review_verdict is not None and grade is None:
        problems.append(
            'review_verdict is set, so review_significance must be set too. '
            'A review without a grade was written under an earlier rubric '
            'and needs a new review')
    if grade is not None and result.review_verdict is None:
        problems.append('review_significance is set without a review_verdict')
    unreviewed = (derived and result.status == 'verified' and
                  result.review_verdict is None)
    if unreviewed and result.trust_level not in ('L1', 'L4'):
        problems.append('a solution sealed without a review is "verified" at '
                        'trust level L1 or L4 only')
    if (result.status in CHECKED_STATUSES and not unreviewed and
            result.review_verdict != seal.APPROVE):
        problems.append(f'status "{result.status}" needs review_verdict '
                        'APPROVE')
    if result.status in _SUBSTANTIVE_STATUSES and grade != SUBSTANTIVE:
        problems.append(f'status "{result.status}" needs review_significance '
                        f'{SUBSTANTIVE}' +
                        (f'; a sound claim graded {grade} stops at '
                         '"verified"' if grade in GRADES else ''))
    return problems


def _run_problems(root: pathlib.Path, result: Result) -> list[str]:
    """Checks ``research_run`` and ``review_run`` (module docstring)."""
    problems = []
    if result.review_verdict is not None:
        for field in ('research_run', 'review_run'):
            if not getattr(result, field):
                problems.append(f'review_verdict is set, so {field} must '
                                'name a run')
    research = parse_run_id(result.research_run or '')
    review = parse_run_id(result.review_run or '')
    if result.research_run and research is None:
        problems.append(f'research_run "{result.research_run}" is not a run id')
    if result.review_run and review is None:
        problems.append(f'review_run "{result.review_run}" is not a run id')
    if research and research[1] in _REVIEWING_ROLES:
        problems.append(f'research_run was played by "{research[1]}", a '
                        'reviewing role')
    if review and review[1] != seal.CLAIM_REVIEWER_ROLE:
        problems.append(f'review_run was played by "{review[1]}", not '
                        f'"{seal.CLAIM_REVIEWER_ROLE}"')
    if research and review and review[0] < research[0]:
        problems.append('review_run started before research_run')
    try:
        entry = freeze.read_seals(root).get(
            f'{result.domain}:{result.result_id}')
    except ValueError:
        entry = None  # freeze check reports a malformed sealed.lock.
    if entry is not None:
        sealed_run = (entry.get('review') or {}).get('run_id')
        if sealed_run != result.review_run:
            problems.append(f'the claim is sealed on review run "{sealed_run}" '
                            f'but review_run is "{result.review_run}"')
    return problems


def _certificate_problems(root: pathlib.Path, result: Result) -> list[str]:
    """Checks where a result's certificates are (module docstring)."""
    problems = []
    for certificate in result.certificates:
        if not certificate.startswith(
                f'{paths.RESULTS_DIR}/{result.result_id}/'):
            problems.append(f'certificate {certificate} is not in '
                            f'{paths.RESULTS_DIR}/{result.result_id}/, where a '
                            'result keeps its certificates')
        elif not (root / certificate).is_file():
            problems.append(f'certificate not found: {certificate}')
    return problems


def claim_theorems(root: pathlib.Path, domain: object,
                   result_id: str) -> list[str]:
    """Returns the theorems that the claim of a result names.

    Args:
        root: Repository root.
        domain: What the result's record gives as its domain.
        result_id: The result, which is also the claim's name.

    Returns:
        The theorems of the claim ``<domain>:<id>``; none if the result has
        no such claim, if the claim names no theorem, or if the domain does
        not load, which the audit reports.
    """
    if not isinstance(domain, str):
        return []
    try:
        targets = domains.load(root, domain).targets
    except domains.DomainError:
        return []
    unit = f'{domain}:{result_id}'
    return [target.theorem for target in targets if target.unit == unit]


def theorem_problem(root: pathlib.Path, domain: object, result_id: str,
                    lean_theorem: object) -> str:
    """Says whether a record names another theorem than its claim, or ''.

    The claim names its theorem in its own file, which a seal protects and
    the audit reads; the record is not sealed. So a record that names a
    theorem names that one, by its full name, and no check has to choose
    between the two.

    Args:
        root: Repository root.
        domain: What the record gives as its domain.
        result_id: The result.
        lean_theorem: What the record gives as ``lean_theorem``.
    """
    theorems = claim_theorems(root, domain, result_id)
    if lean_theorem and theorems and lean_theorem not in theorems:
        return (f'lean_theorem "{lean_theorem}" is not the theorem that the '
                f'claim names, {" or ".join(theorems)}')
    return ''


def _claim_problems(root: pathlib.Path, result: Result) -> list[str]:
    """The claim of a result is in the domain that its record names: what
    checks the one goes by the other."""
    elsewhere = [
        name for name in domains.list_names(root) if name != result.domain and
        result.result_id in domains.claim_ids(root / paths.DOMAINS_DIR / name)
    ]
    return [
        f'the domain is "{result.domain}", and "{name}" has the claim of that '
        'name' for name in elsewhere
    ]


def validate(root: pathlib.Path, result: Result) -> list[str]:
    """Checks one record for internal consistency.

    The rules encode the trust policy: a result may not claim more than its
    weakest component supports, nothing is verified without a Reviewer
    approval and a protected claim, nothing is approved below the grade
    ``SUBSTANTIVE``, and nothing is accepted without a human sign-off.

    Args:
        root: Repository root.
        result: The record to check.

    Returns:
        One message per violated rule.
    """
    problems = []
    heading = title_problem(result.title)
    if heading is not None:
        problems.append(heading)
    if result.trust_level not in TRUST_LEVELS:
        problems.append(f'unknown trust level "{result.trust_level}"')
    if result.status not in STATUSES:
        problems.append(f'unknown status "{result.status}"')
    if result.result_class not in domains.RESULT_CLASSES:
        problems.append(f'unknown result class "{result.result_class}"')
    if result.domain not in domains.list_names(root):
        problems.append(f'unknown domain "{result.domain}"')
    problems += _claim_problems(root, result)
    checked = result.status in CHECKED_STATUSES
    if checked and result.trust_level == 'L5':
        problems.append('L5 (floating point) is evidence, not a verified '
                        'result: use status "evidence"')
    if (checked and result.trust_level in _LEAN_LEVELS and
            not result.lean_theorem):
        problems.append(f'{result.trust_level} needs a lean_theorem')
    if checked and result.trust_level == 'L4' and not result.certificates:
        problems.append('L4 needs at least one certificate')
    named = theorem_problem(root, result.domain, result.result_id,
                            result.lean_theorem)
    problems += [named] if named else []
    problems += informal.problems(root, result)
    problems += _certificate_problems(root, result)
    if result.status == 'accepted' and not result.human_signoff:
        problems.append('status "accepted" needs a human_signoff')
    if result.status == 'accepted' and result.unverified_sources:
        problems.append('status "accepted" needs every source read; '
                        'unverified_sources is not empty')
    problems += _grade_problems(result, _is_derived(root, result))
    problems += _review_problems(root, result)
    problems += _run_problems(root, result)
    problems += sources.result_problems(
        root, result.result_id, result.unverified_sources,
        seal.level(root, f'{result.domain}:{result.result_id}') == seal.DRAFT)
    return [f'{result.result_id}: {problem}' for problem in problems]


_INDEX_HEADER = """\
# Models and results

Generated from the domain packs `domains/<d>/` and the records
`results/<id>/result.json` by `python -m loopgt status --write`.
Do not edit it by hand: `seal-claim` and `auto-setup` regenerate it when
they seal.
"""
_MODELS_HEADER = """\
## Models

One row per domain pack, by name:

*   **Source**: the source of the model, as `setup_review.md` cites it.
*   **Review level**: who compared the Setup with its source: `human`,
    `agent` (sealed after an agent review only) or `draft` (nobody yet);
    `stale` and a reason if a file that its seal rests on changed since.
*   **Calibration targets proved**: how many of the manifest's targets of
    kind `calibration`, known results of the source, `calibration.md`
    records as proved, out of how many. The audit, which CI runs on every
    pull request, is what certifies a proof.
*   **Findings**: what formalising the source showed about it, written by
    agents and not reviewed by a human; `-` if nothing is recorded.
"""
_RESULTS_HEADER = """\
## Results

One row per result, graded `SUBSTANTIVE` first, then `INCREMENTAL`, `KNOWN`
and ungraded, by id within a grade. The id links to the result's summary.
[docs/review_modes.md](../docs/review_modes.md) explains the columns:

*   **Status**: `candidate` (not verified), `evidence` (a numerical
    observation, not a theorem), `verified` (approved by the Reviewer,
    sealed or frozen, and confirmed by the non-LLM verifier), `approved`
    (verified and graded `SUBSTANTIVE`), `accepted` (approved, on a
    human-reviewed specification, and signed off by a human) or
    `rejected`.
*   **Grade**: the Reviewer's grade of significance, `SUBSTANTIVE`,
    `INCREMENTAL` or `KNOWN`; `-` before the first review.
*   **Review level**: who compared the specification, the Setup and the
    claim, with its source: `human`, `agent` (sealed after an agent review
    only) or `draft` (nobody yet); `stale` and a reason if a file that a
    seal of it rests on changed since, which counts as `draft`.
*   **Trust**: the trust level, `L1` to `L5`
    ([docs/trust_levels.md](../docs/trust_levels.md)).
"""
_UNGRADED = '-'
_ABSENT = '-'
# The paragraph of a Setup review that names the source, and the sentence
# about numbering that may end it.
_SOURCE = re.compile(r'^Source:\s+(.+?)\s*(?:\n\s*\n|\Z)', re.M | re.S)
_NUMBERING = re.compile(r'\. [^.]*\brefer to th(?:is|at) paper\.?$')
# A box of the checklist of a Setup review, ticked or not.
_BOX = re.compile(r'\[([ xX])\]')
# The heading of a target's section in calibration.md.
_TARGET_SECTION = re.compile(r'^## `([^`\n]+)`', re.M)
# Characters that would make Markdown render a claim other than as written.
_MARKDOWN_SPECIAL = re.compile(r'([\\`*_\[\]<~|])')


def _cell(text: str) -> str:
    """Makes text fit one cell of a Markdown table."""
    return ' '.join(text.split()).replace('|', '\\|')


def _text_cell(text: str) -> str:
    """Makes free text fit one cell and show as written, ``*`` and all."""
    return _MARKDOWN_SPECIAL.sub(r'\\\1', ' '.join(text.split()))


def stale_label(reasons: list[str]) -> str | None:
    """Returns what the index shows of a stale unit or result in place of
    its review level: ``stale`` and the first reason; None if there is no
    reason."""
    if not reasons:
        return None
    more = f' (and {len(reasons) - 1} more)' if len(reasons) > 1 else ''
    return f'stale: {reasons[0]}{more}'


def _specification(root: pathlib.Path, result: Result) -> str:
    """What the index shows as a result's review level: the level of its
    specification (``seal.result_level``), or ``stale`` and a reason
    (``stale_label``). An informal result's specification is its Setup and
    its challenge (``informal.specification``)."""
    if result.trust_level == informal.TRUST_LEVEL:
        found, _ = informal.parse(result)
        if found is not None:
            return informal.specification(root, found)
    return (stale_label(result_stale(root, result.domain, result.result_id)) or
            seal.result_level(root, result.domain, result.result_id))


def _status(result: Result, state: informal.State | None) -> str:
    """What the index shows as a result's status. An informal result has
    its state after it, with links to the results that make it so: a
    solution of its challenge may have proved it in Lean since, or
    contradicted it (``informal.states``)."""
    if state is None or state.name == result.status:
        return result.status
    by = ', '.join(f'[{name}]({name}/)' for name in state.by)
    return f'{result.status}, {state.name}' + (f' ({by})' if by else '')


def sealed_grade(root: pathlib.Path, result: Result) -> str | None:
    """Returns the grade that a result stands at: the Reviewer's, or, for a
    claim graded ``SUBSTANTIVE`` and ``verified``, the lower grade
    ``INCREMENTAL`` of the approving second review at which ``seal_claim``
    sealed it (``loopgt.pipelines.seal_claim``)."""
    grade = result.review_significance
    path = root / paths.RESULTS_DIR / result.result_id / SECOND_REVIEW_NAME
    if (grade == SUBSTANTIVE and result.status == 'verified' and
            path.is_file() and seal.verdict(path) == seal.APPROVE and
            significance(path) == INCREMENTAL):
        return INCREMENTAL
    return grade


def _grade_order(grade: str | None, result: Result) -> tuple[int, str]:
    """Returns a row's sort key: its grade, ungraded last, then its id."""
    rank = GRADES.index(grade) if grade in GRADES else len(GRADES)
    return rank, result.result_id


def render_table(root: pathlib.Path, results: list[Result]) -> str:
    """Renders the ledger as a Markdown table.

    Args:
        root: Repository root; needed for each review level and to see
            whether a result has a summary.
        results: The records to list, in any order.

    Returns:
        One row per result, in the order of the module docstring. The id
        links to ``<id>/summary.md``, or to ``<id>/`` if the result has no
        summary, relative to ``results/``. ``Review level`` is the review
        level of the result's specification (``seal.result_level``), or
        ``stale`` and a reason (``stale_label``); for an informal result,
        the lower level of its Setup and its challenge
        (``informal.specification``). ``Status`` of an informal result has
        its state after it (``informal.states``), which is derived from
        ``results``: pass every record. ``Grade`` is the grade the result
        stands at (``sealed_grade``), ``-`` before the first review.
    """
    lines = [
        '| Result | Domain | Class | Status | Grade | Review level | Trust '
        '| Claim |',
        '|---|---|---|---|---|---|---|---|',
    ]
    states = informal.states(root, results)
    grades = {found.result_id: sealed_grade(root, found) for found in results}
    for result in sorted(
            results,
            key=lambda result: _grade_order(grades[result.result_id], result)):
        summary = root / paths.RESULTS_DIR / result.result_id / SUMMARY_NAME
        target = f'{result.result_id}/'
        if summary.is_file():
            target += SUMMARY_NAME
        level = _specification(root, result)
        cells = [
            _cell(cell)
            for cell in (f'[{result.result_id}]({target})', result.domain,
                         result.result_class,
                         _status(result, states.get(result.result_id)),
                         grades[result.result_id] or _UNGRADED)
        ]
        cells.append(_text_cell(level))
        cells.append(_cell(result.trust_level))
        cells.append(_text_cell(result.claim))
        lines.append('| ' + ' | '.join(cells) + ' |')
    return '\n'.join(lines) + '\n'


def _read(path: pathlib.Path) -> str:
    """Returns the text of a file, or '' if there is no such file."""
    return path.read_text(encoding='utf-8') if path.is_file() else ''


def setup_review_boxes(root: pathlib.Path, name: str) -> tuple[int, int]:
    """Counts the boxes of the checklist of a pack's Setup review.

    Args:
        root: Repository root.
        name: The domain.

    Returns:
        How many boxes are ticked, and how many there are: ``(0, 0)`` if the
        pack has no checklist.
    """
    boxes = _BOX.findall(
        _read(root / paths.DOMAINS_DIR / name / SETUP_REVIEW_NAME))
    return sum(box != ' ' for box in boxes), len(boxes)


def _source(pack: pathlib.Path) -> str:
    """Returns the source that a pack's Setup review cites."""
    match = _SOURCE.search(_read(pack / SETUP_REVIEW_NAME))
    if match is None:
        return _ABSENT
    return _NUMBERING.sub('', ' '.join(match.group(1).split())).rstrip('.')


def _calibration(root: pathlib.Path, name: str) -> str:
    """Returns ``<proved> / <total>`` for a pack's calibration targets."""
    try:
        domain = domains.load(root, name)
    except domains.DomainError:
        return _ABSENT
    targets = [
        target.theorem.rsplit('.', 1)[-1]
        for target in domain.targets
        if target.unit == name and target.kind == domains.CALIBRATION
    ]
    recorded = set(
        _TARGET_SECTION.findall(_read(domain.path / CALIBRATION_NAME)))
    proved = sum(target in recorded for target in targets)
    return f'{proved} / {len(targets)}'


def _pack_link(pack: pathlib.Path, file: str, text: str, absent: str) -> str:
    """Links ``text`` to a file of a pack; ``absent`` if there is no file."""
    if not (pack / file).is_file():
        return absent
    return f'[{text}](../{paths.DOMAINS_DIR}/{pack.name}/{file})'


def render_models(root: pathlib.Path) -> str:
    """Renders the domain packs as a Markdown table.

    Args:
        root: Repository root.

    Returns:
        One row per pack, by name, with the columns that the index
        explains. Links are relative to ``results/``. A pack that does not
        load still has its row, at the review level ``draft``.
    """
    lines = [
        '| Domain | Source | Review level | Calibration targets proved '
        '| Findings |',
        '|---|---|---|---|---|',
    ]
    for name in domains.list_names(root):
        pack = root / paths.DOMAINS_DIR / name
        proved = _calibration(root, name)
        cells = [
            _cell(name),
            _text_cell(_source(pack)),
            _text_cell(
                stale_label(stale(root, name)) or seal.level(root, name)),
            _pack_link(pack, CALIBRATION_NAME, proved, proved),
            _pack_link(pack, FINDINGS_NAME, FINDINGS_NAME, _ABSENT),
        ]
        lines.append('| ' + ' | '.join(cells) + ' |')
    return '\n'.join(lines) + '\n'


def render_index(root: pathlib.Path, results: list[Result]) -> str:
    """Renders ``results/README.md``: the models, then the results."""
    return '\n'.join([
        _INDEX_HEADER, _MODELS_HEADER,
        render_models(root), _RESULTS_HEADER,
        render_table(root, results)
    ])


def write_index(root: pathlib.Path, results: list[Result]) -> pathlib.Path:
    """Writes ``results/README.md`` and returns its path."""
    index = root / INDEX_PATH
    index.parent.mkdir(parents=True, exist_ok=True)
    index.write_text(render_index(root, results), encoding='utf-8')
    return index


def _written_index(root: pathlib.Path) -> str | None:
    """Returns the text of ``results/README.md``, or None if it is absent."""
    try:
        return (root / INDEX_PATH).read_text(encoding='utf-8')
    except FileNotFoundError:
        return None


def _generated_index(root: pathlib.Path) -> str | None:
    """Returns what ``results/README.md`` should say.

    None if there is no result and no index: such a repository needs none.
    """
    results, _ = load_all(root)
    if not results and not (root / INDEX_PATH).exists():
        return None
    return render_index(root, results)


def index_diff(root: pathlib.Path) -> list[str]:
    """Compares ``results/README.md`` with what the ledger generates.

    Args:
        root: Repository root.

    Returns:
        The lines of a unified diff from the file to the generated text;
        empty if they agree.
    """
    written = _written_index(root)
    generated = _generated_index(root)
    if written == generated:
        return []
    before = (written or '').splitlines()
    after = (generated or '').splitlines()
    return list(
        difflib.unified_diff(before,
                             after,
                             INDEX_PATH,
                             'generated',
                             lineterm='',
                             n=0))


def update_index(root: pathlib.Path) -> bool:
    """Regenerates ``results/README.md`` if it is out of date.

    Args:
        root: Repository root.

    Returns:
        Whether the file was written.
    """
    generated = _generated_index(root)
    if generated is None or generated == _written_index(root):
        return False
    index = root / INDEX_PATH
    index.parent.mkdir(parents=True, exist_ok=True)
    index.write_text(generated, encoding='utf-8')
    return True
