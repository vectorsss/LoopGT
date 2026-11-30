"""A revision round that the operator asks for.

A round of research revises a claim by itself only if the claim's last review
says ``REVISE``; on a branch whose last review says ``APPROVE`` it develops
another claim. The operator can ask for a revision all the same, by the
required changes of a review of their choice (``read``), usually a second
one of which the claim's record knows nothing. The claim must be unsealed and
must have a round left (``require``).

The round is a later round like any other. The Researcher answers the changes
in ``response.md``, sets ``research_run`` and rewrites ``summary.md``, and the
pipeline has the claim reviewed as usual (``claim_review``). The review that
asked for the changes is not part of the claim: the Researcher's task quotes
its required changes, so nothing else has to read the file, and
``response.md`` quotes them again for the Reviewer. Afterwards ``problems``
lists what the research commit lacks; whether ``research_run`` is the round's
own run is checked for every round (``research``).
"""

import dataclasses
import pathlib

from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import stall
from loopgt.records import ledger

CHANGES_HEADING = 'Required changes'
# The section of agents/prompts/research_loop.md for this round.
_ROUND = 'A revision the operator asked for'


@dataclasses.dataclass(frozen=True)
class Revision:
    """What the operator asks for.

    Attributes:
        claim: The claim to revise.
        review: The review file, from the repository root.
        changes: The text of its section ``CHANGES_HEADING``.
    """
    claim: str
    review: str
    changes: str

    def instruction(self, domain: str) -> str:
        """Returns what the Researcher's task says first."""
        return (
            f'Domain: {domain}. Follow agents/prompts/research_loop.md for one '
            'unattended round: the operator asks for a revision of the claim '
            f'{self.claim} by the required changes of the review '
            f'{self.review}, whatever the claim\'s last review says. Run the '
            f'round "{_ROUND}" of step 4 for {self.claim}, and develop no '
            'other claim.')

    def quotation(self) -> str:
        """Returns the required changes, as the task quotes them."""
        quoted = '\n'.join(
            f'> {line}' if line else '>' for line in self.changes.splitlines())
        return (f'The required changes, word for word from {self.review}:\n\n'
                f'{quoted}')


def read(root: pathlib.Path, claim: str, review: pathlib.Path) -> Revision:
    """Reads the required changes of the review that a revision answers.

    Args:
        root: Repository root.
        claim: The claim to revise.
        review: The review file, in the form of ``agents/roles/reviewer.md``.
            It lies in the repository, where the Researcher can read it.

    Returns:
        The revision to ask for.

    Raises:
        PipelineError: If the file is not in the repository, does not exist
            or lists no required change.
    """
    path = review.resolve()
    if not path.is_relative_to(root.resolve()):
        raise pipeline.PipelineError(
            f'{review} is outside the repository, where the Researcher may '
            'not be able to read it: copy it to notes/ first')
    if not path.is_file():
        raise pipeline.PipelineError(f'there is no review file {review}')
    text = path.read_text(encoding='utf-8', errors='replace')
    changes = (claim_review.section(text, CHANGES_HEADING) or '').strip()
    if not changes or not stall.required_changes(text):
        raise pipeline.PipelineError(
            f'{review} lists no required change, so there is nothing to revise '
            f'the claim by: it needs a section "{CHANGES_HEADING}" with '
            'numbered items (agents/roles/reviewer.md)')
    return Revision(claim, path.relative_to(root.resolve()).as_posix(), changes)


def require(root: pathlib.Path, repository: delivery.Repository, domain: str,
            revision: Revision) -> None:
    """Checks that the claim of a revision can have another round.

    Raises:
        PipelineError: If the claim is not in the work tree, is protected, or
            has used its review rounds on this branch.
    """
    unit = seal.parse_unit(f'{domain}:{revision.claim}')
    claim_review.require_draft(root, unit)
    rounds = claim_review.review_rounds(
        repository, repository.merge_base(delivery.DEFAULT_BRANCH),
        revision.claim)
    if len(rounds) >= claim_review.MAX_ROUNDS:
        raise pipeline.PipelineError(
            f'{unit.name} has had {len(rounds)} review rounds on this branch, '
            f'and a claim has at most {claim_review.MAX_ROUNDS}')


def _own_text(text: str) -> str:
    """Returns the part of a summary.md that the Researcher writes."""
    return claim_review.remove_section(text,
                                       claim_review.RECORD_HEADING).strip()


def problems(root: pathlib.Path, repository: delivery.Repository, start: str,
             claim: str) -> list[str]:
    """Lists what the research of a revision round lacks.

    Args:
        root: Repository root.
        repository: The work tree, at the round's research commit.
        start: The commit that the round started from.
        claim: The claim that it revised.

    Returns:
        One message for ``response.md`` and one for ``summary.md`` if the
        round left it as it was, not counting the section of ``summary.md``
        that the pipeline writes.
    """
    directory = f'{paths.RESULTS_DIR}/{claim}'
    found = []
    for name in (claim_review.RESPONSE_NAME, ledger.SUMMARY_NAME):
        path = f'{directory}/{name}'
        before = after = ''
        if repository.git('ls-tree', '--name-only', start, '--', path):
            before = repository.git('show', f'{start}:{path}')
        if (root / path).is_file():
            after = (root / path).read_text(encoding='utf-8').strip()
        if name == ledger.SUMMARY_NAME:
            before, after = _own_text(before), _own_text(after)
        if before == after:
            found.append(f'{claim}: the revision did not rewrite {path}')
    return found
