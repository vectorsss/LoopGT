"""Unattended research: rounds of the research loop on one domain.

A round is two runs, both headless on an ``agent/`` branch. The pipeline
starts the Researcher, which follows ``agents/prompts/research_loop.md`` up to
the round's research commit and starts no Reviewer. Then the pipeline starts
the Reviewer on that commit's claim, records its review and makes the review
commit (``claim_review``). The Researcher may start other roles itself, as
separate runs. The pipeline checks the preconditions before the runs and
summarises what they left behind afterwards: the verdicts and grades of the
results the branch touches, the ledger and the frozen files. All of that comes
from files and run records, none from what an agent said, except the line with
which a Researcher ends a round with no claim (below).

On a home branch, ``main`` or a paper's (``delivery``, "Home branches"),
the pipeline creates a new branch. On an ``agent/`` branch it continues
there, so that a later run delivers the next round to the same pull request
(``AGENTS.md``, Git). A round's work is what its branch adds to its home.
It creates the branch only after it has checked what can fail without the
agents (``pipeline.check_start``, for both roles), and deletes it again if
the Researcher does not start.

Rounds that wait for their review
=================================

A branch with a research commit and no review of it is a round that waits for
its review (``claim_review``), for example because the Reviewer failed or its
backend was not available. Nothing is delivered, and ``next_steps`` says how
to continue: run on that branch, the pipeline starts no Researcher, but only
the Reviewer, and then delivers the round.

A branch whose claim has a final verdict already, approved or ``rejected``,
for example because that review was run by hand, is a round that ended: run
on that branch, the pipeline starts no agent and delivers the round as it
is, so that ``auto-paper`` can take it. It starts a Researcher there only to
revise the claim (``revise``) or to have it reviewed under the current
rubric (``re_review``).

More than one candidate
=======================

A round can end in a final outcome below ``SUBSTANTIVE``: the claim is
approved but graded ``INCREMENTAL`` or ``KNOWN``, or its status is
``rejected``. Its pull request is then complete, and with
``candidates`` above 1 the pipeline goes on with a new candidate: back on
the home branch, on a new branch, which gets a pull request of its own. The new
Researcher is told which candidates came before and where their reviews
are. A round with no claim (below) goes on in the same way. The pipeline
stops at the first round that is neither (a claim graded ``SUBSTANTIVE``,
a claim still under review, a round with problems, or one that was
interrupted or waits for its review) and after ``candidates`` candidates.

Rounds with no claim
====================

When no candidate survives the cheap tests or the literature search, the
Researcher writes its reasons in ``notes/``, makes no commit and ends its
final message with ``OUTCOME: no claim`` (``interruption.found_no_claim``).
If it left no uncommitted change, the round is complete with no claim and
counts as one of the ``candidates``. Nothing is delivered, and the branch
is deleted if this round created it and it has no commit: HEAD returns to
the branch the round started from.

Interrupted rounds
==================

A Researcher run that made no commit but left work interrupted its round
(``interruption``). Nothing is delivered, ``next_steps`` says how to
continue, and a run on that branch resumes the round.

A new review under the current rubric
=====================================

A claim whose last review has no ``SIGNIFICANCE`` line was judged under an
earlier rubric. With ``re_review`` the first round does not develop a
claim: the Researcher opens a new round for that claim without changing
it, and the Reviewer judges it under the current rubric. The pipeline
refuses unless the branch contains ``main``, so that the Reviewer reads
the current rubric, and afterwards reports every file the round changed
outside the response, the record, the summary and the review files
(``new_review``).

A revision the operator asked for
=================================

With ``revise`` the first round revises a claim by the required changes of a
review that the operator names, whatever the claim's last review says
(``revision``). The Researcher gets those changes as its task; otherwise it
is a later round, reviewed as usual. A round that changes another claim is a
problem, and then no Reviewer starts.

The round limit
===============

A claim has at most ``MAX_ROUNDS`` review rounds; after the last one
without ``APPROVE`` it is ``rejected``. When a round ends that way, the
outcome carries the review of every round, read from the review commits on
the branch, so that the command line can print the stall report of
``stall``: the required changes of each round, by kind.

Claims graded KNOWN
===================

The owner's policy: a claim approved and graded ``SUBSTANTIVE`` or
``INCREMENTAL`` is merged and sealed. One graded ``KNOWN`` is by default
closed without merging, after its lesson is recorded in
``NEGATIVE_EXAMPLES``, which only the owner edits. So for such a claim the
outcome's next step says to close the pull request instead of naming
``seal-claim``, and the outcome carries a ready entry for that file: the
section **Negative example** that the Reviewer drafts for a ``KNOWN``
grade, or one built from ``result.json`` if the review has none. The owner
may still merge a ``KNOWN`` claim; ``seal_claim`` then seals it as before.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import pathlib

from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import new_review
from loopgt.pipelines import pipeline
from loopgt.pipelines import research_outcome
from loopgt.pipelines import revision

RESEARCHER_ROLE = 'researcher'


def researcher_task(domain: str,
                    re_review: str | None = None,
                    earlier: Sequence[research_outcome.ResearchOutcome] = (),
                    revise: revision.Revision | None = None) -> str:
    """Returns the Researcher's task for one unattended round.

    Args:
        domain: The domain.
        re_review: A claim to have reviewed again under the current rubric,
            instead of developing a claim.
        earlier: The candidates this invocation already finished.
        revise: What to revise, instead of developing a claim.
    """
    if revise:
        first = revise.instruction(domain)
    elif re_review:
        first = (
            f'Domain: {domain}. Follow agents/prompts/research_loop.md for one '
            f'unattended round: the claim {re_review} was reviewed under an '
            'earlier version of agents/prompts/review_rubric.md, so its last '
            'review has no SIGNIFICANCE line. Run the round "New review under '
            f'the current rubric" of step 4 for {re_review}; do not change the '
            'claim, its evidence or its proofs.')
    else:
        first = (
            f'Domain: {domain}. Follow agents/prompts/research_loop.md for one '
            'unattended round: if this branch already holds a claim whose last '
            'review says REVISE, run that claim\'s next round; otherwise '
            'develop one new claim.')
    parts = [
        first + ' Stop after the round\'s research commit, with nothing left '
        'uncommitted. Start no Reviewer and write no review file: when your '
        'run has ended, auto-research starts the Reviewer, records its verdict '
        'and commits the review.'
    ]
    if revise:
        parts.append(revise.quotation())
    if earlier:
        lines = [
            f'*   {result_id} on the branch {outcome.branch}: '
            f'{outcome.verdicts[result_id] or "no verdict"}, graded '
            f'{outcome.grades[result_id] or "-"}, status '
            f'{outcome.statuses[result_id] or "-"}. Read it with: git show '
            f'{outcome.branch}:{paths.RESULTS_DIR}/{result_id}/'
            f'{seal.CLAIM_REVIEW_FILE}'
            for outcome in earlier
            for result_id in outcome.verdicts
        ] + [
            f'*   Run {outcome.run_id} found no claim. Its reasons, with the '
            f'candidates it dropped: {outcome.no_claim}'
            for outcome in earlier
            if outcome.no_claim
        ]
        parts.append(
            'This session already took these candidates to a final outcome '
            'below SUBSTANTIVE, each on a branch of its own that this branch '
            'does not contain, or found no claim. Read their reviews and '
            'reasons before you choose, and develop a different candidate, '
            'not a restatement of one of them or of a dropped one:\n\n' +
            '\n'.join(lines))
    parts += [
        pipeline.UNATTENDED,
        'Write every commit message as AGENTS.md says: a subject of at most '
        '72 characters, then, after a blank line, at most two sentences; the '
        'CI gate fails the pull request for a longer subject. Details '
        'belong in the files, not in the message. Do not seal anything and '
        'do not change sealed.lock.',
    ]
    return '\n\n'.join(parts)


def _continue_command(domain: str,
                      options: research_outcome.ResearchOptions,
                      re_review: str | None = None) -> str:
    """Returns the command that continues a round which did not end."""
    argv = ['python', '-m', 'loopgt', 'auto-research', domain]
    if re_review:
        argv += ['--re-review', re_review]
    if options.permission:
        argv += ['--permission', options.permission]
    if options.allow_unlocked:
        argv.append('--allow-unlocked')
    if options.bot:
        argv.append('--bot')
    if options.deliver != delivery.NONE:
        argv += ['--deliver', options.deliver]
    return ' '.join(argv)


def _interrupted_outcome(
        this: research_outcome.Round,
        left: interruption.Interruption) -> research_outcome.ResearchOutcome:
    """Returns the outcome of an interrupted round, with how to continue."""
    step = (f'Run {left.runs[-1]} ended before it committed; the round\'s '
            f'work is uncommitted on {left.branch}. Leave the work tree as it '
            'is and continue the round on that branch, from its checkpoint: '
            f'`{_continue_command(this.domain, this.options)}`'
            f'{this.remaining()}')
    return _without_commit(left.runs[-1],
                           left.branch,
                           next_steps=(step,),
                           interrupted=left)


def _without_commit(run_id: str,
                    branch: str,
                    next_steps: tuple[str, ...] = (),
                    **fields) -> research_outcome.ResearchOutcome:
    """Returns the outcome of a round that made no commit."""
    return research_outcome.ResearchOutcome(run_id=run_id,
                                            branch=branch,
                                            commits=(),
                                            verdicts={},
                                            grades={},
                                            statuses={},
                                            problems=(),
                                            next_steps=next_steps,
                                            **fields)


@dataclasses.dataclass(frozen=True)
class _Task:
    """What a round asks of its Researcher.

    Attributes:
        text: The round's task, which an interruption records.
        prompt: What this run is told: the task, or how to resume it.
        re_review: The claim of a new review, if the round is one.
        revise: The claim of a revision the operator asked for, if it is one.
    """
    text: str
    prompt: str
    re_review: str | None
    revise: str | None


def _round_task(domain: str, options: research_outcome.ResearchOptions,
                number: int,
                earlier: Sequence[research_outcome.ResearchOutcome],
                resumed: interruption.Interruption | None) -> _Task:
    """Returns the task of a round, or of the interrupted round it resumes."""
    if resumed:
        return _Task(resumed.task, interruption.resume_task(domain, resumed),
                     resumed.re_review, resumed.revise)
    re_review = options.re_review if number == 1 else None
    revise = options.revise if number == 1 else None
    text = researcher_task(domain, re_review, earlier, revise)
    return _Task(text, text, re_review, revise.claim if revise else None)


def _round_branch(repository: delivery.Repository, domain: str, number: int,
                  resumed: interruption.Interruption | None) -> str:
    """Returns the round's branch: the resumed round's, or an agent/ one.

    A new branch does not exist yet: ``pipeline.run_role_on_branch`` creates
    it.
    """
    if resumed:
        return resumed.branch
    suffix = f'-{number}' if number > 1 else ''
    return delivery.branch_for_agents(
        repository, f'{delivery.AGENT_PREFIX}{delivery.slug(domain)}-research-'
        f'{delivery.stamp()}{suffix}')


@dataclasses.dataclass(frozen=True)
class _Research:
    """The research part of a round, done.

    Attributes:
        run_id: The Researcher's run.
        start: The commit it started from.
        claim: The claim that now waits for its review, or None.
        re_review: The claim of a new review, if the round is one.
        problems: What is wrong with the research commits.
    """
    run_id: str
    start: str
    claim: str | None
    re_review: str | None
    problems: tuple[str, ...] = ()


def _ended_without_commit(
    this: research_outcome.Round, record: run_record.RunRecord, task: _Task,
    resumed: interruption.Interruption | None
) -> research_outcome.ResearchOutcome:
    """Says how a round whose run made no commit ended: no claim or interrupted.

    Raises:
        PipelineError: If neither: the run failed, was voided or left nothing.
    """
    context, repository, branch = this.context, this.repository, this.branch
    if interruption.found_no_claim(context.root, repository, record):
        if repository.drop_empty_branch(branch, this.origin):
            context.log(f'deleted {branch}, which has no commit')
            branch = this.origin
        notes = interruption.no_claim_notes(record.run_id)
        return _without_commit(record.run_id, branch, no_claim=notes)
    left = interruption.detect(context.root, repository, record, task.text,
                               task.re_review, task.revise, resumed)
    if left:
        interruption.save(context.root, left)
        return _interrupted_outcome(this, left)
    pipeline.require_ok(record)
    raise pipeline.PipelineError(
        f'run {record.run_id} made no commit and left no work; see notes/ '
        f'and {paths.RUNS_DIR}/{record.run_id}/')


def _decided_claim(this: research_outcome.Round) -> str | None:
    """Returns a claim that the round's branch reviewed, whose last review is
    final: it approves the claim, or the claim is ``rejected``."""
    root = this.context.root
    for claim in research_outcome.touched_results(this.repository, this.base):
        if claim_review.last_review_commit(this.repository, this.base,
                                           claim) is None:
            continue
        review = root / paths.RESULTS_DIR / claim / seal.CLAIM_REVIEW_FILE
        if (seal.verdict(review) == seal.APPROVE or
                research_outcome.read_record(
                    root, claim).get('status') == claim_review.REJECTED):
            return claim
    return None


def _decided_outcome(this: research_outcome.Round,
                     claim: str) -> research_outcome.ResearchOutcome:
    """Delivers a round that ended before this run, as it is."""
    run_id = research_outcome.read_record(this.context.root,
                                          claim).get('research_run') or ''
    return _delivered(this, research_outcome.round_outcome(this, run_id),
                      this.options.re_review)


def _waiting_claim(this: research_outcome.Round) -> str | None:
    """Returns the claim on the round's branch that waits for its review."""
    return claim_review.waiting(
        this.context.root, this.repository, this.domain, this.base,
        research_outcome.touched_results(this.repository, this.base))


def _research_done(this: research_outcome.Round, record: run_record.RunRecord,
                   start: str, task: _Task) -> _Research:
    """Returns what a completed Researcher run that committed left to review.

    Commits that change review files are a problem, and then no Reviewer
    starts: the review is the pipeline's to start and to commit. So are
    commits that leave nothing to review, or another claim than the one to
    revise.

    Raises:
        PipelineError: If the run left HEAD on another branch, or the review
            of its claim could not count.
    """
    current = this.repository.branch()
    if current != this.branch:
        raise pipeline.PipelineError(
            f'run {record.run_id} left HEAD on '
            f'"{current or "a detached commit"}", not on {this.branch}, so '
            'nothing was reviewed or delivered')
    changed = this.repository.git('diff', '--name-only', f'{start}..HEAD', '--',
                                  paths.RESULTS_DIR).splitlines()
    written = [
        path for path in changed if path.count('/') == 2 and
        claim_review.is_review_file(path.split('/')[1], path)
    ]
    claim = None if written else _waiting_claim(this)
    problems = ()
    if written:
        problems = (
            f'run {record.run_id} committed review files '
            f'({", ".join(written)}), so the pipeline started no Reviewer; in '
            'an unattended round it starts the Reviewer and commits the review '
            'itself',)
    elif claim is None:
        problems = (f'run {record.run_id} committed no change of a claim, so '
                    'no Reviewer was started',)
    elif task.revise and claim != task.revise:
        problems = (f'run {record.run_id} was to revise {task.revise} but '
                    f'changed {claim}, so no Reviewer was started',)
        claim = None
    elif task.revise:
        problems = tuple(
            revision.problems(this.context.root, this.repository, start, claim))
    return _Research(record.run_id, start, claim, task.re_review, problems)


def _research_waiting(this: research_outcome.Round, claim: str) -> _Research:
    """Returns the research of a round that an earlier run left unreviewed."""
    run_id = research_outcome.read_record(this.context.root,
                                          claim).get('research_run') or ''
    start = claim_review.last_review_commit(this.repository, this.base, claim)
    return _Research(run_id, start or this.base, claim, this.options.re_review)


def _waiting_outcome(this: research_outcome.Round, research: _Research,
                     reason: str) -> research_outcome.ResearchOutcome:
    """Returns the outcome of a round that has no review, and how to get it."""
    claim = research.claim
    command = _continue_command(this.domain, this.options, research.re_review)
    reason = f'{reason[:1].upper()}{reason[1:].rstrip(".")}'
    step = (f'{claim} has its research commit on {this.branch} and waits for '
            f'its review. {reason}. To continue, run the review, and only the '
            f'review, on that branch: `{command}`{this.remaining()}')
    status = research_outcome.read_record(this.context.root,
                                          claim).get('status')
    return dataclasses.replace(_without_commit(research.run_id,
                                               this.branch,
                                               next_steps=(step,),
                                               waiting=claim),
                               commits=this.added(),
                               verdicts={claim: None},
                               grades={claim: None},
                               statuses={claim: status},
                               problems=research.problems)


def _finish(this: research_outcome.Round,
            research: _Research) -> research_outcome.ResearchOutcome:
    """Has the round's claim reviewed and delivers the round."""
    context, repository = this.context, this.repository
    problems = research.problems
    review_run = refutation_run = None
    if research.claim:
        number = 1 + len(
            claim_review.review_rounds(repository, this.base, research.claim))
        last = number >= claim_review.MAX_ROUNDS
        try:
            review = claim_review.review_claim(context, repository, this.domain,
                                               research.claim, number, last)
        except claim_review.ReviewMissingError as error:
            return _waiting_outcome(this, research, str(error))
        review_run = review.run_id
        refutation_run = review.refutation.run_id if review.refutation else None
        problems += review.problems
    outcome = research_outcome.round_outcome(this, research.run_id)
    if research.re_review:
        problems += tuple(
            new_review.problems(repository, research.start, research.re_review))
    outcome = dataclasses.replace(outcome,
                                  problems=outcome.problems + problems,
                                  review_run=review_run,
                                  refutation_run=refutation_run)
    return _delivered(this, outcome, research.re_review)


def _delivered(this: research_outcome.Round,
               outcome: research_outcome.ResearchOutcome,
               re_review: str | None) -> research_outcome.ResearchOutcome:
    """Delivers a round's branch as ``options.deliver`` asks."""
    repository = this.repository
    return dataclasses.replace(
        outcome,
        delivered=pipeline.publish_agent_work(
            this.context, repository, this.options.deliver, this.branch,
            repository.commits_since(this.base),
            f'Research on {this.domain}: ' +
            (', '.join(outcome.verdicts) or 'no result'),
            research_outcome.summary(outcome, this.domain, re_review)))


def _round(
    context: pipeline.Context,
    repository: delivery.Repository,
    domain: str,
    options: research_outcome.ResearchOptions,
    number: int,
    earlier: Sequence[research_outcome.ResearchOutcome],
    resumed: interruption.Interruption | None = None
) -> research_outcome.ResearchOutcome:
    """Runs and delivers one round, or finishes one that did not end."""
    base = repository.merge_base(repository.home())
    this = research_outcome.Round(
        context, repository, domain, options, number, repository.branch(),
        _round_branch(repository, domain, number, resumed), base,
        frozenset(repository.commits_since(base)))
    claim = None if resumed else _waiting_claim(this)
    decided = None if (resumed or claim or options.revise or
                       options.re_review) else _decided_claim(this)
    if decided:
        context.log(f'{decided} has a final verdict on {this.branch} already, '
                    'so no agent runs: the round is delivered as it is')
        return _decided_outcome(this, decided)
    if claim and options.revise:
        raise pipeline.PipelineError(
            f'{claim} waits for its review on {this.branch}; run that first, '
            'without --revise')
    roles = claim_review.ROLES
    if claim is None:
        roles = (RESEARCHER_ROLE, *roles)
    pipeline.check_start(context, *roles)
    pipeline.check_later_round(context, repository, this.branch,
                               options.deliver)
    if claim:
        context.log(f'{claim} waits for its review on {this.branch}, so only '
                    'the refuter and the Reviewer run')
        return _finish(this, _research_waiting(this, claim))
    start = repository.git('rev-parse', 'HEAD')
    task = _round_task(domain, options, number, earlier, resumed)
    record = pipeline.run_role_on_branch(context, repository, this.branch,
                                         RESEARCHER_ROLE, task.prompt)
    if resumed:
        interruption.save_resumption(context.root, record.run_id, resumed)
    if not this.added():
        return _ended_without_commit(this, record, task, resumed)
    pipeline.require_ok(record)
    return _finish(this, _research_done(this, record, start, task))


def _describe(outcome: research_outcome.ResearchOutcome) -> str:
    """Says in one line how a round ended, for the log."""
    if outcome.interrupted:
        return (f'{outcome.branch}: interrupted, run {outcome.run_id} left '
                'its work uncommitted')
    if outcome.no_claim:
        return f'no claim, run {outcome.run_id}; reasons in {outcome.no_claim}'
    if outcome.waiting:
        return f'{outcome.branch}: {outcome.waiting} waits for its review'
    results = ', '.join(
        f'{result_id} {verdict or "no verdict"}/'
        f'{outcome.grades[result_id] or "-"}/'
        f'{outcome.statuses[result_id] or "-"}'
        for result_id, verdict in outcome.verdicts.items()) or 'no result'
    where = outcome.delivered.pull_request or outcome.branch
    return f'{where}: {results}'


def auto_research(
    root: pathlib.Path,
    domain: str,
    options: research_outcome.ResearchOptions = research_outcome.
    ResearchOptions(),
    environ: Mapping[str, str] | None = None,
    executor: runner.Executor = runner.run_subprocess,
    git_runner: delivery.Runner = delivery.run_subprocess,
    log: pipeline.Log = pipeline.log_to_stderr,
    earlier: Sequence[research_outcome.ResearchOutcome] = ()
) -> tuple[research_outcome.ResearchOutcome, ...]:
    """Runs the research loop without a human: one round per candidate.

    Args:
        root: Repository root.
        domain: The domain to research. Its Setup must be sealed or
            frozen.
        options: Run flags, candidates and delivery.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.
        earlier: Candidates that an earlier invocation took to a final
            outcome below ``SUBSTANTIVE`` or found no claim for, which the
            Researcher of a new candidate is told about, as of those of
            this invocation (``auto-paper`` runs one candidate at a time).

    Returns:
        One outcome per candidate, in order. There is more than one only
        if ``options.candidates`` allows it and every round but the last
        ended with no claim or in a final outcome below ``SUBSTANTIVE``
        (``goes_on``). A round that was interrupted or waits for its review
        is the last one.

    Raises:
        PipelineError: If the Setup is a draft, ``candidates`` is below 1,
            the claim to review again or to revise does not qualify, a
            round to resume or to review waits, a Researcher's run fails or
            left nothing and did not end with no claim, a run is voided, the
            Reviewer moved HEAD, or the claim that waits for its review
            cannot have one.
        delivery.DeliveryError: If the work tree has changes other than
            a resumed round's, HEAD is on an unsuitable branch, the
            branch's pull request was opened by another identity than this
            delivery's, or a git or gh command fails.
        backends.BackendError: If no backend can be chosen for the
            Researcher or the Reviewer, or it cannot serve the settings.
        run_record.RunRefusedError: If a run would be refused, for example
            because the frozen files changed, or ``options.bot`` is set and
            the bot is not set up or gets no token.
        run_record.AgentNotFoundError: If the Researcher's agent is not
            installed.
    """
    domains.load(root, domain)
    if seal.level(root, domain) == seal.DRAFT:
        raise pipeline.PipelineError(
            f'the Setup of {domain} is a draft: seal or freeze it first '
            '(python -m loopgt levels)')
    if options.candidates < 1:
        raise pipeline.PipelineError('candidates must be at least 1')
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    resumed = interruption.find(root, repository)
    if resumed:
        if options.re_review or options.revise:
            raise pipeline.PipelineError(
                f'the run {resumed.runs[-1]} left an interrupted round on '
                'this branch; continue it without --re-review and --revise')
        interruption.require_only_its_changes(repository, resumed)
    if options.re_review:
        new_review.require(root, repository, domain, options.re_review)
    if options.revise:
        revision.require(root, repository, domain, options.revise)
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    bot=options.bot,
                                    roles=(RESEARCHER_ROLE,
                                           *claim_review.ROLES))
    home = repository.home()
    outcomes = []
    for number in range(1, options.candidates + 1):
        if outcomes:
            if not repository.is_clean():
                log('the work tree is not clean after the last round, so no '
                    'further candidate starts')
                break
            repository.git('switch', '-q', home)
            log(f'{domain}: candidate {number} of {options.candidates}')
        elif resumed:
            log(f'{domain}: continuing the round that run '
                f'{resumed.runs[-1]} interrupted on {resumed.branch}')
        outcome = _round(context, repository, domain, options, number,
                         [*earlier, *outcomes],
                         resumed if number == 1 else None)
        outcomes.append(outcome)
        log(f'{domain}: candidate {number}: {_describe(outcome)}')
        if not research_outcome.goes_on(outcome):
            break
    return tuple(outcomes)
