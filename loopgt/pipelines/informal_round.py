"""The checks of a round of informal proofs, in their order.

A round of provers leaves drafts of informal results of one challenge
(``informal_runs.Draft``), each on a commit of its own. ``check`` puts
them through the checks of ``informal_checks`` so that the cheapest check
that can stop a draft runs first, and so that a round of several provers
pays the readings of about one draft a direction:

1.  Every draft: the numerical test, then the fidelity of its statement.
2.  Of each direction, the drafts that are left are taken best value
    first. The best one gets the two readings of its proof; the next one
    enters only if it does not pass.
3.  If two directions each have a draft left, the two are read together.
4.  Each draft that is left: the refutation of its statement, the review
    of record, the blind review. If it stops here or in step 3, the next
    one of its direction enters, with the two readings and these three
    checks, and is not read together with the other direction again.

So a direction ends with one draft that passed every check, or none.

A check that does not come about (``informal_checks.UNREAD``) is run once
more. If it does not come about twice, the draft stops there and is not
faulted: its verdict says that the check could not be made, and the next
round may hand the draft in again.
"""

from collections.abc import Sequence
import dataclasses

from loopgt.core import challenges
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_checks
from loopgt.pipelines import informal_runs
from loopgt.pipelines import pipeline

# The checks of every draft, of the best draft of a direction, and of a
# draft that the readings left standing.
_FIRST = (informal_checks.NUMERIC, informal_checks.FIDELITY)
_READINGS = (informal_checks.DRAFT, informal_checks.LEMMAS)
_LAST = (informal_checks.REFUTATION, informal_checks.REVIEW,
         informal_checks.SECOND)

ACCEPTED = 'accepted'
STOPPED = 'stopped'
NOT_CHECKED = 'not checked'
SET_ASIDE = 'set aside'


@dataclasses.dataclass(frozen=True)
class Verdict:
    """What the checks of a round say of one draft.

    Attributes:
        draft: The draft, with its reports, its findings and its runs.
        outcome: ``ACCEPTED`` if it passed every check; ``STOPPED`` if a
            check faulted it; ``NOT_CHECKED`` if a check did not come about
            twice; ``SET_ASIDE`` if a better draft of its direction was
            accepted before its turn.
        check: The check that it stopped at, or ''.
        reason: Why it is not accepted, or ''.
    """
    draft: informal_runs.Draft
    outcome: str
    check: str = ''
    reason: str = ''

    @property
    def accepted(self) -> bool:
        """Whether the draft passed every check."""
        return self.outcome == ACCEPTED


class _Round:
    """The drafts of a round and where each stopped."""

    def __init__(self, context: pipeline.Context,
                 repository: delivery.Repository, base: str,
                 drafts: Sequence[informal_runs.Draft]):
        self.context = context
        self.repository = repository
        self.base = base
        self.drafts = list(drafts)
        # By the position of the draft in the round.
        self.stopped: dict[int, informal_checks.Finding] = {}
        self.accepted: set[int] = set()

    def _stop(self, index: int,
              finding: informal_checks.Finding) -> informal_checks.Finding:
        self.stopped[index] = finding
        return finding

    def passes(self, index: int, names: Sequence[str]) -> bool:
        """Runs checks of one draft, in order, until one does not pass."""
        draft = self.drafts[index]
        for name in names:
            wanted = informal_checks.by_name(name)
            finding = informal_runs.run(self.context, self.repository, draft,
                                        wanted)
            if finding.outcome == informal_checks.UNREAD:
                finding = informal_runs.run(self.context, self.repository,
                                            draft, wanted)
            if not finding.passed:
                self._stop(index, finding)
                return False
        return True

    def queue(self, side: str) -> list[int]:
        """The drafts of a direction that no check stopped, best first."""
        found = [
            index for index, draft in enumerate(self.drafts)
            if draft.side == side and index not in self.stopped
        ]
        if side == challenges.LOWER:
            return sorted(found, key=lambda index: -self.drafts[index].value)
        if side == challenges.UPPER:
            return sorted(found, key=lambda index: self.drafts[index].value)
        return found

    def read(self, side: str) -> int | None:
        """Gives the best draft of a direction that is left the readings of
        its proof, then the next one if it does not pass; returns the first
        that passes, or None."""
        for index in self.queue(side):
            if self.passes(index, _READINGS):
                return index
        return None

    def together(self, chosen: Sequence[int]) -> None:
        """Has the drafts that the readings left, one a direction, read
        together."""
        drafts = [self.drafts[index] for index in chosen]
        found = informal_runs.run_round(self.context, self.repository,
                                        self.base, drafts)
        if any(finding.outcome == informal_checks.UNREAD
               for finding in found.values()):
            found = informal_runs.run_round(self.context, self.repository,
                                            self.base, drafts)
        for index in chosen:
            finding = found[self.drafts[index].result]
            if not finding.passed:
                self._stop(index, finding)

    def finish(self, side: str, index: int | None) -> None:
        """Takes the draft of a direction through the last checks, and the
        next ones of the direction if it stops."""
        while index is not None:
            if index not in self.stopped and self.passes(index, _LAST):
                self.accepted.add(index)
                return
            index = self.read(side)

    def verdict(self, index: int) -> Verdict:
        """What the round says of one draft."""
        draft = self.drafts[index]
        if index in self.accepted:
            return Verdict(draft, ACCEPTED)
        finding = self.stopped.get(index)
        if finding is None:
            return Verdict(
                draft,
                SET_ASIDE,
                reason='a better draft of its direction passed every check')
        outcome = (NOT_CHECKED
                   if finding.outcome == informal_checks.UNREAD else STOPPED)
        return Verdict(draft, outcome, finding.check, finding.reason)


def check(context: pipeline.Context, repository: delivery.Repository, base: str,
          drafts: Sequence[informal_runs.Draft]) -> list[Verdict]:
    """Puts the drafts of a round through their checks (module docstring).

    Args:
        context: The pipeline's context.
        repository: The repository.
        base: The commit that the drafts were written on.
        drafts: The drafts of one challenge, each on its commit.

    Returns:
        The verdict on each draft, in the order given. At most one draft of
        a direction is accepted.

    Raises:
        PipelineError: If a run was voided, or no second model is set for
            the second reading (``informal_runs.second_environ``).
    """
    informal_runs.second_environ(context.environ)
    found = _Round(context, repository, base, drafts)
    for index in range(len(found.drafts)):
        found.passes(index, _FIRST)
    sides = list(dict.fromkeys(draft.side for draft in found.drafts))
    chosen = {side: found.read(side) for side in sides}
    left = [index for index in chosen.values() if index is not None]
    if len(left) > 1:
        found.together(left)
    for side in sides:
        found.finish(side, chosen[side])
    return [found.verdict(index) for index in range(len(found.drafts))]
