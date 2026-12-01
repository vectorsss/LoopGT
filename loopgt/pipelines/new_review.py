"""A new review of a claim under the current rubric.

A claim whose last review has no ``SIGNIFICANCE`` line was judged under an
earlier rubric. The research pipeline can run a round that leaves the claim
as it is and asks a Reviewer to judge it under the current rubric
(``research``, "A new review under the current rubric"). ``require`` checks
that a claim qualifies before that round, and ``problems`` lists what the
round changed beyond what it may.
"""

import pathlib

from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import unit_runs

# What a round of a new review may change in results/<id>/, besides the
# review files. The pipeline adds the round's runs to runs.json.
_FILES = frozenset({
    claim_review.RESPONSE_NAME, ledger.RECORD_NAME, ledger.SUMMARY_NAME,
    unit_runs.FILE_NAME
})


def require(root: pathlib.Path, repository: delivery.Repository, domain: str,
            claim: str) -> None:
    """Checks that a claim may have a new review under the current rubric.

    Raises:
        PipelineError: If the claim does not exist, is protected, has no
            review or one with a grade already, or the branch lacks
            ``main``.
    """
    unit = seal.parse_unit(f'{domain}:{claim}')
    claim_review.require_draft(root, unit)
    review = root / seal.review_file(unit)
    if seal.verdict(review) is None:
        raise pipeline.PipelineError(
            f'{seal.review_file(unit)} has no verdict, so there is nothing to '
            'review again')
    grade = ledger.significance(review)
    if grade is not None:
        raise pipeline.PipelineError(
            f'{seal.review_file(unit)} already has a grade ({grade}), so it '
            'was written under the current rubric. A new review comes only '
            'with a new round of research')
    main = repository.git('rev-parse', delivery.DEFAULT_BRANCH)
    if repository.merge_base(delivery.DEFAULT_BRANCH) != main:
        raise pipeline.PipelineError(
            f'this branch does not contain {delivery.DEFAULT_BRANCH}, so the '
            'Reviewer would read an old rubric. Rebase it onto '
            f'{delivery.DEFAULT_BRANCH} first (docs/review_modes.md)')


def problems(repository: delivery.Repository, start: str,
             claim: str) -> list[str]:
    """Lists what a round of a new review changed beyond what it may."""
    prefix = f'{paths.RESULTS_DIR}/{claim}/'
    found = []
    for path in repository.git('diff', '--name-only', f'{start}..HEAD',
                               '--').splitlines():
        name = path[len(prefix):] if path.startswith(prefix) else ''
        if not (name in _FILES or claim_review.is_review_file(claim, path) or
                name.startswith(f'{run_files.DIR_NAME}/')):
            found.append(
                f'{claim}: a new review under the current rubric may change '
                'only response.md, result.json, summary.md, runs.json, the '
                f'published files of runs and review files in {prefix}, but '
                f'this round changed {path}')
    return found
