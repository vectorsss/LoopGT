"""What a research round is given, and what it ends with.

``ResearchOptions`` are the options of ``auto-research``; a round's state
as it goes is a ``Round``. When a round ends, ``round_outcome`` reads what it
left behind (the results that the branch touches, their verdicts and
grades, the run records) into a ``ResearchOutcome``, and ``summary`` writes
the report that the command line prints, with the next step and, for a
claim graded ``KNOWN``, a ready entry for ``NEGATIVE_EXAMPLES``.
``goes_on`` decides whether ``--candidates`` starts another candidate.
``research`` runs the rounds.
"""

from collections.abc import Mapping
import dataclasses
import json
import pathlib

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import pipeline
from loopgt.pipelines import revision
from loopgt.pipelines import stall
from loopgt.records import ledger

# Human-curated and frozen: agents draft entries, only the owner adds them.
NEGATIVE_EXAMPLES = 'agents/review_examples/negative_examples.md'

_NEGATIVE_EXAMPLE_HEADING = 'Negative example'


@dataclasses.dataclass(frozen=True)
class ResearchOptions:
    """Options of the research pipeline.

    Attributes:
        permission: Permission level of the Researcher, of the runs it
            starts and of the Reviewer, or None for the environment's level
            for the role and then ``pipeline.DEFAULT_PERMISSION``.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        deliver: One of ``delivery.LEVELS``. The research and the review are
            committed in any case; ``push`` and ``pr`` push the branch and
            open or update its pull request.
        candidates: How many candidates to take to a final outcome, each on
            its own branch, as long as each ends below ``SUBSTANTIVE``.
        re_review: A claim whose last review was written under an earlier
            rubric. The first round asks for its new review instead of
            developing a claim.
        revise: What to revise in the first round, instead of developing a
            claim.
        bot: The Researcher, every run it starts and the Reviewer act on
            GitHub as the bot, the review commit is the bot's, and delivery
            pushes and opens the pull request as the bot (``delivery``, "Who
            pushes").
    """
    permission: str | None = None
    allow_unlocked: bool = False
    deliver: str = delivery.NONE
    candidates: int = 1
    re_review: str | None = None
    revise: revision.Revision | None = None
    bot: bool = False


@dataclasses.dataclass(frozen=True)
class ResearchOutcome:
    """What one round left behind.

    Attributes:
        run_id: The Researcher's run. In a round that waited for its review,
            the one that ``result.json`` names.
        branch: The branch that holds the work, or after a round with no
            claim whose branch was deleted, the branch it started from.
        commits: The commits this round added, oldest first.
        verdicts: For each result the branch touches, the verdict in its
            ``review.md``, or None.
        grades: For the same results, the grade in ``review.md``, or None.
        statuses: For the same results, the status in ``result.json``, or
            None.
        problems: Ledger and frozen-file problems found afterwards.
        next_steps: What the owner does next, one step per line.
        delivered: What delivery did.
        stalled: For each result whose round ``MAX_ROUNDS`` ended without
            a final verdict, the review of each of its rounds, oldest first.
        negative_examples: For each claim approved and graded ``KNOWN``, a
            ready entry for ``NEGATIVE_EXAMPLES``, which only the owner
            edits.
        interrupted: The interruption, if the run ended before its first
            commit but left work. Then nothing was delivered, and
            ``next_steps`` says how to continue the round.
        no_claim: If the round ended with no claim, the notes file with
            the Researcher's reasons. Then nothing was delivered.
        review_run: The Reviewer's run, if its review was recorded.
        refutation_run: The refuter's run of that review
            (``claim_review``), if the review was recorded.
        waiting: The claim that waits for its review, if the round has its
            research commit but no review. Then nothing was delivered, and
            ``next_steps`` says how to continue the round.
    """
    run_id: str
    branch: str
    commits: tuple[str, ...]
    verdicts: Mapping[str, str | None]
    grades: Mapping[str, str | None]
    statuses: Mapping[str, str | None]
    problems: tuple[str, ...]
    next_steps: tuple[str, ...]
    delivered: delivery.Delivered = delivery.Delivered()
    stalled: Mapping[str,
                     stall.Rounds] = dataclasses.field(default_factory=dict)
    negative_examples: Mapping[str,
                               str] = dataclasses.field(default_factory=dict)
    interrupted: interruption.Interruption | None = None
    no_claim: str | None = None
    review_run: str | None = None
    refutation_run: str | None = None
    waiting: str | None = None


@dataclasses.dataclass(frozen=True)
class Round:
    """What is fixed when a round starts.

    Attributes:
        context: The pipeline context.
        repository: The work tree.
        domain: The domain under research.
        options: The options of the invocation.
        number: Which candidate of the invocation this is, from 1.
        origin: The branch HEAD was on.
        branch: The round's branch.
        base: Where that branch leaves its home (``delivery``, "Home
            branches").
        known: The commits since ``base`` that the round did not make.
    """
    context: pipeline.Context
    repository: delivery.Repository
    domain: str
    options: ResearchOptions
    number: int
    origin: str
    branch: str
    base: str
    known: frozenset[str]

    def added(self) -> tuple[str, ...]:
        """Returns the commits the round has made so far, oldest first."""
        return tuple(
            commit for commit in self.repository.commits_since(self.base)
            if commit not in self.known)

    def remaining(self) -> str:
        """Says, if so, that the round is not the last one asked for."""
        if self.options.candidates <= self.number:
            return ''
        return ('. The remaining candidates did not start; run auto-research '
                f'from {self.repository.home(self.branch)} for them '
                'afterwards')


def read_record(root: pathlib.Path, result_id: str) -> dict:
    """Returns a result's ``result.json``, or {} if it cannot be read."""
    try:
        record = json.loads((root / paths.RESULTS_DIR / result_id /
                             ledger.RECORD_NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}
    return record if isinstance(record, dict) else {}


def _run_problems(root: pathlib.Path, domain: str, result_id: str,
                  run_id: str) -> list[str]:
    """Checks the runs a result names against the local run records."""
    record = read_record(root, result_id)
    if not record:
        return []  # The ledger reports unreadable records.
    problems = []
    if record.get('research_run') != run_id:
        problems.append(f'{result_id}: research_run is '
                        f'"{record.get("research_run")}", not this run, '
                        f'{run_id}')
    review_run = record.get('review_run')
    if review_run:
        review = pipeline.read_record(root, review_run)
        if (review.get('role') != seal.CLAIM_REVIEWER_ROLE or
                review.get('status') != run_record.COMPLETED or
                review.get('reviewed_unit') != f'{domain}:{result_id}'):
            problems.append(
                f'{result_id}: review_run {review_run} is not a completed '
                f'review run of {domain}:{result_id} in {paths.RUNS_DIR}/')
    return problems


def touched_results(repository: delivery.Repository, base: str) -> list[str]:
    """Lists the result ids with files under ``results/`` changed since base."""
    output = repository.git('diff', '--name-only', f'{base}..HEAD', '--',
                            paths.RESULTS_DIR)
    ids = {
        line.split('/')[1]
        for line in output.splitlines()
        if line.count('/') >= 2
    }
    return sorted(ids)


def _stalled(repository: delivery.Repository, base: str,
             verdicts: Mapping[str, str | None]) -> dict[str, stall.Rounds]:
    """Finds the results whose last round ended without a final verdict."""
    stalled = {}
    for result_id, verdict in verdicts.items():
        if verdict != seal.REVISE:
            continue
        rounds = claim_review.review_rounds(repository, base, result_id)
        if len(rounds) >= claim_review.MAX_ROUNDS:
            stalled[result_id] = rounds
    return stalled


def negative_example(review: str) -> str | None:
    """Returns the section **Negative example** of a review, or None.

    A Reviewer that grades a claim ``KNOWN`` drafts there an entry for
    ``NEGATIVE_EXAMPLES`` (``agents/roles/reviewer.md``). The section starts
    at a heading ``Negative example`` of any level and ends at the next
    heading of the same or a higher level, or at the grade.

    Args:
        review: The text of ``review.md``.

    Returns:
        The section's text without its heading, or None if the review has
        no such section or it is empty.
    """
    text = claim_review.section(review, _NEGATIVE_EXAMPLE_HEADING)
    return (text or '').strip() or None


def _fallback_entry(root: pathlib.Path, result_id: str, branch: str) -> str:
    """Builds an entry for a KNOWN claim whose review drafted none."""
    claim = read_record(root, result_id).get('claim') or result_id
    review = f'{paths.RESULTS_DIR}/{result_id}/{seal.CLAIM_REVIEW_FILE}'
    return (f'*   **Claim:** {claim}\n'
            '    **Why rejected:** sound, but graded KNOWN; the reason is in '
            f'`{review}` on the branch `{branch}`.\n'
            '    **Lesson:** (the review drafted none; write it from the '
            'review)')


def _negative_examples(root: pathlib.Path, grades: Mapping[str, str | None],
                       verdicts: Mapping[str, str | None],
                       branch: str) -> dict[str, str]:
    """Returns a ready negative-examples entry for each approved KNOWN claim.

    The entry is the review's section **Negative example**, or one built
    from ``result.json`` if the review has none.
    """
    entries = {}
    for result_id, verdict in verdicts.items():
        if verdict != seal.APPROVE or grades.get(result_id) != ledger.KNOWN:
            continue
        review = (root / paths.RESULTS_DIR / result_id /
                  seal.CLAIM_REVIEW_FILE).read_text(encoding='utf-8')
        entries[result_id] = (negative_example(review) or
                              _fallback_entry(root, result_id, branch))
    return entries


def _next_steps(verdicts: Mapping[str, str | None],
                grades: Mapping[str, str | None], branch: str) -> list[str]:
    """Says what the owner does next for each approved claim.

    A claim graded ``SUBSTANTIVE`` or ``INCREMENTAL`` is merged and then
    sealed. One graded ``KNOWN`` is by default closed without merging,
    after the owner has recorded its lesson (``docs/review_modes.md``).
    """
    steps = []
    for result_id, verdict in verdicts.items():
        if verdict != seal.APPROVE:
            continue
        if grades.get(result_id) == ledger.KNOWN:
            steps.append(
                f'{result_id} is graded KNOWN, so by default its pull request '
                'is closed without merging (docs/review_modes.md). The owner '
                f'adds its entry to {NEGATIVE_EXAMPLES}, then closes it: '
                f'`gh pr close {branch}`')
        else:
            steps.append('After the merge, on this machine: `python -m '
                         f'loopgt seal-claim {result_id} --deliver pr`')
    return steps


def summary(outcome: ResearchOutcome, domain: str,
            re_review: str | None) -> str:
    """Renders the pull request description."""
    if re_review:
        lines = [
            f'A new review of `{re_review}` under the current rubric, by '
            f'`auto-research` on `{domain}`.', ''
        ]
    else:
        lines = [f'One round of `auto-research` on `{domain}`.', '']
    lines += [
        f'*   `{result_id}`: {verdict or "no verdict"}, graded '
        f'{outcome.grades[result_id] or "-"}'
        for result_id, verdict in outcome.verdicts.items()
    ] or ['No result was touched.']
    if outcome.problems:
        lines += ['', 'Problems found afterwards:', '']
        lines += [f'*   {problem}' for problem in outcome.problems]
    if outcome.next_steps:
        lines += ['', 'Next:', '']
        lines += [f'*   {step}' for step in outcome.next_steps]
    for result_id, entry in outcome.negative_examples.items():
        lines += [
            '', f'Entry for `{NEGATIVE_EXAMPLES}` (`{result_id}`, graded '
            'KNOWN; only the owner adds it):', '', '```markdown', entry, '```'
        ]
    for result_id, rounds in outcome.stalled.items():
        lines += [
            '', f'`{result_id}` used its {claim_review.MAX_ROUNDS} review '
            'rounds without a final verdict.', '', '```',
            stall.render(f'{domain}:{result_id}', rounds).rstrip('\n'), '```'
        ]
    return '\n'.join(lines) + '\n'


def _problems(root: pathlib.Path, domain: str, run_id: str,
              verdicts: Mapping[str, str | None]) -> list[str]:
    """Lists ledger, frozen-file and run problems after a round."""
    results, problems = ledger.load_all(root)
    for result in results:
        problems.extend(ledger.validate(root, result))
    problems.extend(freeze.check(root))
    for result_id in verdicts:
        problems.extend(_run_problems(root, domain, result_id, run_id))
    return problems


def round_outcome(this: Round, run_id: str) -> ResearchOutcome:
    """Collects what a round that made commits left."""
    root, repository = this.context.root, this.repository
    touched = touched_results(repository, this.base)
    reviews = {
        result_id: root / paths.RESULTS_DIR / result_id / seal.CLAIM_REVIEW_FILE
        for result_id in touched
    }
    verdicts = {
        result_id: seal.verdict(review) for result_id, review in reviews.items()
    }
    grades = {
        result_id: ledger.significance(review)
        for result_id, review in reviews.items()
    }
    branch = repository.branch()
    return ResearchOutcome(
        run_id=run_id,
        branch=branch,
        commits=this.added(),
        verdicts=verdicts,
        grades=grades,
        statuses={
            result_id: read_record(root, result_id).get('status')
            for result_id in touched
        },
        problems=tuple(_problems(root, this.domain, run_id, verdicts)),
        next_steps=tuple(_next_steps(verdicts, grades, branch)),
        stalled=_stalled(repository, this.base, verdicts),
        negative_examples=_negative_examples(root, grades, verdicts, branch))


def goes_on(outcome: ResearchOutcome) -> bool:
    """Whether the next candidate may start after this round.

    That is: the round ended with no claim, or in a final outcome below
    ``SUBSTANTIVE``: it was not interrupted, does not wait for its review,
    left no problem, touched at least one result, and every result it
    touched is approved with the grade ``INCREMENTAL`` or ``KNOWN``, or has
    the status ``rejected``.
    """
    if outcome.no_claim:
        return True
    if (outcome.interrupted or outcome.waiting or outcome.problems or
            not outcome.verdicts):
        return False
    for result_id, verdict in outcome.verdicts.items():
        if verdict == seal.APPROVE:
            if outcome.grades[result_id] not in (ledger.INCREMENTAL,
                                                 ledger.KNOWN):
                return False
        elif outcome.statuses[result_id] != claim_review.REJECTED:
            return False
    return True
