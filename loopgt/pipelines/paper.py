"""``auto-paper``: one paper, one command, one pull request.

``auto_paper`` takes a domain from its source to its results on one branch,
``paper/<domain>-<stamp>``, which reaches ``main`` as one pull request. The
branch is a small ``main``: every stage runs on a branch of its own that
leaves the paper's tip, exactly as the stage's pipeline would run from
``main``, and is merged into the paper's branch by a merge commit whose
message names it (``ci/gate/stages.py``, ``docs/ci.md``, "Stages of a
paper")::

    LoopGT-Stage: <kind> <unit>

The CI gate reads such a pull request stage by stage, each with the rules
that the stage would have had as a pull request of its own.

The stages, in order, each skipped when the repository already has what it
makes:

1.  ``setup``: ``auto-setup`` models, reviews and seals the Setup, on a
    ``seal/`` branch. It needs ``--source`` unless the domain's Setup is
    sealed or frozen already.
2.  ``calibrate``: ``calibrate`` proves the Setup's own targets, on an
    ``agent/`` branch. If a target stays open, the paper stops: a model that
    cannot prove the known results of its source is not used, unless
    ``allow_open_calibration``.
3.  ``survey``: ``auto-research --survey`` lists the open questions, on an
    ``agent/`` branch, if the domain has no ``frontier.md`` yet; with
    ``survey``, again once the paper merged a research or solve stage since
    its last survey, or if it has none, so that the survey reads the results
    that came after the last one. A Reviewer checks and ranks the questions
    first (``survey_review``). The challenges of the new questions follow
    in stage 4. No new survey starts while another stage is in progress.
    With ``questions``, every survey of the paper also considers the
    owner's questions in that file (``survey``, "The owner's questions").
4.  ``challenge``: ``auto-challenge`` states each open question in Lean and
    seals it, one ``seal/`` branch and one stage per question. A challenge
    that is not sealed in its rounds stays on its branch, and the paper
    goes on.
5.  ``solve``, with ``auto_solve`` only: Solvers on each sealed, calibrated
    challenge, whose best solutions are merged and sealed (``paper_solve``).
6.  ``research`` (``paper_research``): ``auto-research`` takes one candidate
    at a time to a final verdict, round by round on its ``agent/`` branch.
    An approved claim graded ``SUBSTANTIVE`` or ``INCREMENTAL`` is merged,
    and ``seal-claim`` seals it at once in a ``seal`` stage, so that the
    next candidate can build on it. A claim graded ``KNOWN`` or ``rejected``
    stays on its branch, as does a round with no claim (the owner's policy,
    ``docs/review_modes.md``); the next Researcher is told about them.
7.  ``index``: the record of the paper, ``domains/<d>/paper_runs/``
    (``loopgt.records.paper_runs``), is written, and the index of the
    results regenerated, if either differs, on a ``seal/`` branch. The
    record keeps what the pull request's description says and the
    repository would not: the branches left aside, why, and the claim and
    the review on each, and the runs of every stage.

A stage is merged only by ``git merge --no-ff`` of a branch that starts at
the paper's tip and holds no merge commit and no commit with a stage line,
so that what the gate reads as a stage is what the stage's pipeline made
(``docs/ci.md``, "What CI does not check"). After each merge the checks of
the gate run on the paper's branch, as a maintainer's pull request, if the
work tree has them (``paper_record.Gate``); a stage that fails them is not
merged.

From a statement
================

With ``statement`` the paper has no source: it starts from a question that
its owner wrote down (``paper_statement``). A Reviewer searches the
literature of the question first, the Setup is made for the statement
unless the domain has a sealed one, the question joins the list of open
questions in place of a survey, and the challenge and the Solvers take that
question alone. No research follows.

Where it stops, and how it goes on
==================================

The command decides the next stage from the repository, so running it again
goes on where it stopped. It stops, with the paper's branch as it is, when
the Setup is not sealed in its rounds, a calibration target stays open, a
survey's commits have problems, a research round is interrupted, waits for
its review or has problems, or the checks of a stage or of the end fail. A
stage that stopped halfway leaves HEAD on its branch, and the same command,
run there, continues it. What the command needs to remember between runs,
the stage in progress, the candidates taken to an end and the branches left
aside, is in ``runs/paper/<branch>.json``, which is not committed.

Started on ``main`` it opens a new paper's branch, unless an unmerged one
of the domain exists; started on a ``paper/`` branch it continues that
paper.

Delivery
========

With ``push`` the paper's branch is pushed after every stage, and with
``pr`` a draft pull request is opened at the first push, whose description
is the report of the paper (``paper_record.report``), renewed at every
push. Before a push the command checks that ``origin`` still has the commit
it pushed last, so it never overwrites a push that someone else made. At
the end it brings in ``main`` if ``main`` moved
(``redelivery.rebase_paper``), regenerates the index, runs the checks of
the whole pull request and audits the domain once more, because a later
stage can break a proof that only an earlier stage had (``docs/ci.md``,
"What CI does not check"). Then it pushes, marks the
pull request as ready and prints the command that merges it at the commit
it pushed.

The pull request is the owner's: a maintainer's pull request from a
``paper/`` branch is what the gate reads by stages. ``bot`` makes the agents
act as the bot, as in each pipeline, never the delivery.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import pathlib

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import runner
from loopgt.pipelines import budget
from loopgt.pipelines import calibration
from loopgt.pipelines import challenge
from loopgt.pipelines import delivery
from loopgt.pipelines import executor as executor_lib
from loopgt.pipelines import paper_record
from loopgt.pipelines import paper_research
from loopgt.pipelines import paper_solve
from loopgt.pipelines import paper_stages
from loopgt.pipelines import paper_statement
from loopgt.pipelines import pipeline
from loopgt.pipelines import redelivery
from loopgt.pipelines import research_outcome
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import setup
from loopgt.pipelines import stall
from loopgt.pipelines import survey
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import paper_runs

SETUP = 'setup'
CALIBRATE = 'calibrate'
SURVEY = 'survey'
CHALLENGES = 'challenges'
SOLVE = paper_solve.SOLVE
RESEARCH = paper_research.RESEARCH
# What ``until`` may name, in the order the stages run.
UNTIL = (SETUP, CALIBRATE, SURVEY, CHALLENGES, SOLVE, RESEARCH)
_FAILING = frozenset({
    lean_audit.FORBIDDEN_AXIOMS,
    lean_audit.STATEMENT_MISMATCH,
    lean_audit.VACUOUS,
    lean_audit.BUILD_FAILED,
})
_CHECKED = frozenset({'verified', 'approved', 'accepted'})


@dataclasses.dataclass(frozen=True)
class PaperOptions:
    """Options of ``auto-paper``.

    Attributes:
        source: What to formalise, as ``auto-setup`` takes it; needed only
            while the Setup is a draft.
        until: The last stage to run, one of ``UNTIL``.
        candidates: How many research candidates to take to a final
            outcome; 0 runs no research.
        challenges: How many open questions get a sealed challenge, all if
            None.
        allow_open_calibration: Go on when a calibration target stays open.
        checkers: Ask the Modeler for certificate checkers and fixtures.
        max_rounds: The round limit of the Setup and of each challenge.
        survey: Survey the open questions again, although the domain has
            them (``_survey_due``).
        questions: A file of the owner's questions for the survey
            (``survey.read_questions``), or None. The paper keeps its path,
            as it keeps ``source``.
        statement: A statement file (``paper_statement.read``), or None:
            the paper starts from the owner's question and has no source
            (module docstring). The paper keeps its path too.
        auto_solve: Run Solvers on the sealed challenges (stage 5).
        solvers: How many Solvers run at once, at most.
        solve_rounds: How many rounds of Solvers each challenge gets.
        planning: A planner gives the Solvers of a round their routes, where
            the round is worth a plan (``solve``, "Planning").
        advisor: An Advisor leaves notes on the process before a round of
            Solvers that follows an attempt that did not hold (``solve``,
            "Advice").
        orchestrator: The Orchestrator decides the steps of the Solvers on
            each challenge, in place of the fixed order (``solve``,
            "Steps").
        budget: The weighted tokens that the agent runs of this command may
            use (``budget``); past it, the paper stops at the next stage or
            the next question, and the next run goes on. None for no limit.
        skip_build: Seal without requiring the Lean modules to build.
        permission: Permission level of every agent, or None for the
            environment's.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        bot: The agents act on GitHub as the bot.
        deliver: ``commit``, ``push`` or ``pr`` (module docstring).
        revise: A merged claim that is not sealed and the path of a review
            file to revise it by first (``paper_research``), or None.
    """
    source: str | None = None
    until: str = RESEARCH
    candidates: int = 1
    challenges: int | None = None
    allow_open_calibration: bool = False
    checkers: bool = False
    max_rounds: int = setup.DEFAULT_MAX_ROUNDS
    survey: bool = False
    questions: str | None = None
    statement: str | None = None
    auto_solve: bool = False
    solvers: int = paper_solve.DEFAULT_SOLVERS
    solve_rounds: int = paper_solve.DEFAULT_ROUNDS
    planning: bool = True
    advisor: bool = False
    orchestrator: bool = False
    budget: int | None = None
    skip_build: bool = False
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False
    deliver: str = delivery.COMMIT
    revise: tuple[str, str] | None = None


@dataclasses.dataclass(frozen=True)
class PaperOutcome:
    """What ``auto_paper`` left behind.

    Attributes:
        branch: The paper's branch.
        complete: Whether every stage asked for is done and the checks of
            the end passed.
        stopped: Why the command stopped, or ''.
        voided: Whether a run was voided, which stopped everything.
        merged: The stages merged by this invocation, as their lines.
        report: The report of the paper, in Markdown.
        pull_request: The URL of the pull request, if there is one.
        merge_command: The command that merges it, once it is complete.
    """
    branch: str
    complete: bool
    stopped: str
    voided: bool
    merged: tuple[str, ...]
    report: str
    pull_request: str | None = None
    merge_command: str | None = None


# The paper stops here; the message says why.
_Stop = paper_record.Stop


@dataclasses.dataclass
class _Paper:
    """One invocation of ``auto_paper``.

    Its session, ``session``, is the command's (``pipeline.Session``):
    ``auto-setup`` and ``auto-challenge`` run in it, so that a stage that
    an earlier attempt began goes on with its runs.
    """
    root: pathlib.Path
    domain: str
    options: PaperOptions
    environ: Mapping[str, str] | None
    executor: runner.Executor
    build_runner: lean_audit.Runner
    git_runner: delivery.Runner
    gate: paper_record.Gate | None
    log: pipeline.Log
    repository: delivery.Repository
    state: paper_record.State
    runner_factory: seal_solutions.RunnerFactory = (
        seal_solutions.subprocess_runner)
    merged: list[str] = dataclasses.field(default_factory=list)
    voided: bool = False
    session: pipeline.Session = dataclasses.field(
        default_factory=pipeline.Session)

    @property
    def branch(self) -> str:
        """The paper's branch."""
        return self.state.branch

    def save(self) -> None:
        """Writes the paper's state."""
        paper_record.save_state(self.root, self.state)

    def record_runs(self, line: str, run_ids: Sequence[str]) -> None:
        """Notes the agent runs of a stage, each once."""
        noted = self.state.runs.setdefault(line, [])
        noted.extend(run for run in run_ids if run not in noted)
        self.save()

    def _used(self) -> float:
        """The weighted tokens that the runs of this command have used."""
        before = self.session.paper_runs or frozenset()
        return budget.spent(self.root, [
            run for runs in self.state.runs.values()
            for run in runs if run not in before
        ])

    def budget_left(self) -> float | None:
        """Returns what is left of the paper's budget for the runs of this
        command, None without a budget. It is above 0: a budget that is
        spent stops the paper before anything asks (``check_budget``)."""
        limit = self.options.budget
        return None if limit is None else max(limit - self._used(), 1.0)

    def check_budget(self) -> None:
        """Stops the paper once the runs of this command have spent its
        budget (``budget``); says how much they have spent otherwise.

        Raises:
            Stop: If they have spent it.
        """
        limit = self.options.budget
        if limit is None:
            return
        used = self._used()
        if used >= limit:
            raise _Stop(f'the budget of {budget.show(limit)} tokens is spent: '
                        f'the runs of this command used {budget.show(used)}, '
                        'weighted (docs/agents.md, "Profiles"). Run '
                        'auto-paper again to go on, with a budget for the '
                        'next part')
        self.log(f'{self.domain}: {budget.show(used)} of a budget of '
                 f'{budget.show(limit)} tokens spent')

    def resuming(self, line: str) -> str | None:
        """Returns the branch of the stage in progress if it is ``line``'s
        and HEAD is on it."""
        found = self.state.in_progress
        if (found and found.get('stage') == line and
                self.repository.branch() == found.get('branch')):
            return str(found['branch'])
        return None

    def side(self, line: str, name: str) -> str:
        """Returns the ``seal/`` branch of a stage, which it creates at the
        paper's tip unless HEAD is on it already."""
        resumed = self.resuming(line)
        if resumed:
            return resumed
        self.home()
        branch = self.repository.free_name(
            f'{delivery.SEAL_PREFIX}{delivery.slug(name)}-{delivery.stamp()}')
        self.repository.switch_new(branch)
        self.state.in_progress = {'branch': branch, 'stage': line}
        self.save()
        return branch

    def home(self) -> None:
        """Switches to the paper's branch."""
        if self.repository.branch() != self.branch:
            self.repository.git('switch', '-q', self.branch)

    def leave(self, branch: str, why: str, unit: str | None = None) -> None:
        """Leaves a stage's branch aside and switches to the paper's.

        Args:
            branch: The stage's branch.
            why: Why it stays aside.
            unit: The unit it holds, if one: the record of the paper keeps
                its review (``paper_record.build_record``).
        """
        self.home()
        self.state.left.append({'branch': branch, 'why': why, 'unit': unit})
        if (self.state.in_progress and
                self.state.in_progress.get('branch') == branch):
            self.state.in_progress = None
        self.save()
        self.log(f'left {branch} aside: {why}')

    def drop(self, branch: str) -> None:
        """Deletes a stage's branch that holds nothing to merge."""
        self.home()
        if branch != self.branch:
            self.repository.git('branch', '-q', '-D', branch)
        self.state.in_progress = None
        self.save()

    def check_branch(self, side: str) -> list[str]:
        """Returns the commits of a stage's branch, after checking its form.

        Raises:
            PipelineError: If it does not start at the paper's tip, or holds
                a merge commit or a commit with a stage line.
        """
        git = self.repository.git
        tip = git('rev-parse', self.branch)
        if git('merge-base', tip, side) != tip:
            raise pipeline.PipelineError(
                f'{side} does not start at the tip of {self.branch}, so it is '
                'not merged: a stage starts where the paper stands. Rebase it '
                f'onto {self.branch} and run auto-paper again')
        if git('rev-list', '--merges', f'{tip}..{side}'):
            raise pipeline.PipelineError(
                f'{side} holds a merge commit, which no stage may hold, so it '
                'is not merged')
        commits = git('rev-list', '--reverse', f'{tip}..{side}').split()
        marked = [
            commit for commit in commits
            if paper_record.stage_lines(git('log', '-1', '--format=%B', commit))
        ]
        if marked:
            raise pipeline.PipelineError(
                f'the commit {marked[0][:12]} on {side} has a '
                f'{paper_record.TRAILER} line, which only the merge of a stage '
                'has, so it is not merged')
        return commits

    def merge(self, side: str, line: str, subject: str) -> None:
        """Merges a stage's branch into the paper's, with its stage line.

        A branch with nothing to merge is deleted, and no stage is merged.

        Raises:
            _Stop: If the checks of the gate fail on the merge; it is undone
                and the stage's branch stays.
        """
        if not self.check_branch(side):
            self.log(f'{side} has nothing to merge for the stage "{line}"')
            self.drop(side)
            return
        self.home()
        self.repository.git('merge', '--quiet', '--no-ff', '-m', subject, '-m',
                            f'{paper_record.TRAILER}: {line}', side)
        problems = self.check(paper_record.STAGE_MODULES)
        if problems:
            self.repository.git('reset', '--quiet', '--hard', 'HEAD^')
            self.state.in_progress = {'branch': side, 'stage': line}
            self.save()
            raise _Stop(f'the stage "{line}" fails the checks of the gate, so '
                        f'it was not merged and stays on {side}:\n  ' +
                        '\n  '.join(problems))
        self.repository.git('branch', '-q', '-D', side)
        self.state.in_progress = None
        self.merged.append(line)
        self.save()
        self.log(f'{self.branch}: merged the stage "{line}"')
        self.publish()

    def check(self, modules: Sequence[str]) -> list[str]:
        """Runs checks of the gate on the paper's branch."""
        if self.gate is None:
            return []
        base = self.repository.git('merge-base',
                                   paper_record.upstream(self.repository),
                                   self.branch)
        head = self.repository.git('rev-parse', self.branch)
        return self.gate(self.root, base, head, self.branch, modules)

    def publish(self, ready: bool = False, stopped: str = '') -> str | None:
        """Pushes the paper's branch and opens or renews its pull request,
        as far as the delivery asks (module docstring).

        Returns:
            The URL of the pull request, if there is one.
        """
        level = self.options.deliver
        if not delivery.at_least(level, delivery.PUSH):
            return None
        repository = self.repository
        remote = repository.remote_head(self.branch)
        if remote is not None and remote != self.state.pushed:
            raise pipeline.PipelineError(
                f'{delivery.REMOTE}/{self.branch} is at {remote[:12]}, not at '
                'the commit this command pushed last '
                f'({(self.state.pushed or "none")[:12]}): someone else pushed '
                'to it. Look at it before you go on; nothing was pushed')
        head = repository.git('rev-parse', self.branch)
        if head != remote:
            repository.git('push', '--quiet', '-u',
                           f'--force-with-lease={self.branch}:{remote or ""}',
                           delivery.REMOTE, self.branch)
            self.state.pushed = head
            self.save()
        if not delivery.at_least(level, delivery.PR):
            return None
        body = paper_record.report(self.root, self.repository, self.state,
                                   stopped)
        if self.state.pull_request is None:
            self.state.pull_request = repository.open_pull_request(
                self.branch, f'Paper: {self.domain}', body, draft=True)
            self.save()
        else:
            repository.edit_pull_request(self.branch, body)
        if ready:
            repository.mark_ready(self.branch)
        return self.state.pull_request


def _setup_stage(paper: _Paper) -> None:
    """Stage 1 (module docstring)."""
    name = paper.domain
    if name in domains.list_names(paper.root) and seal.level(
            paper.root, name) != seal.DRAFT:
        return
    source = paper_statement.setup_source(paper)
    from_statement = source is not None
    if not from_statement:
        source = paper.options.source or paper.state.source
        if not source:
            raise _Stop(f'the Setup of {name} is not sealed yet, so auto-paper '
                        'needs --source, the paper or notes to formalise, or '
                        '--statement, a question to start from')
        paper.state.source = source
    line = f'{SETUP} {name}'
    side = paper.side(line, f'{name}-setup')
    options = paper.options
    outcome = setup.auto_setup(paper.root,
                               name,
                               source,
                               setup.SetupOptions(
                                   max_rounds=options.max_rounds,
                                   permission=options.permission,
                                   skip_build=options.skip_build,
                                   allow_unlocked=options.allow_unlocked,
                                   deliver=delivery.COMMIT,
                                   checkers=options.checkers,
                                   bot=options.bot,
                                   statement=from_statement),
                               environ=paper.environ,
                               executor=paper.executor,
                               build_runner=paper.build_runner,
                               git_runner=paper.git_runner,
                               log=paper.log,
                               session=paper.session)
    paper.record_runs(line, outcome.run_ids)
    if not outcome.sealed:
        raise _Stop(
            f'the Setup of {name} is not sealed after {outcome.rounds} '
            f'round(s); its draft is on {side}, not committed. Run auto-paper '
            'again on that branch to continue.\n\n' +
            stall.render(name, outcome.review_rounds))
    paper.merge(side, line, f'Merge the Setup of {name}')


def _calibrate_stage(paper: _Paper) -> None:
    """Stage 2 (module docstring).

    A calibration that left targets open stays on its branch. With
    ``allow_open_calibration`` the next run merges that branch as it is;
    otherwise it tries again on a new branch, because the gate takes a
    model's record of runs in the last commit of a stage only.
    """
    name = paper.domain
    line = f'{CALIBRATE} {name}'
    if line in paper_record.merged_stages(paper.repository, paper.branch):
        return
    options = paper.options
    found = paper.state.in_progress or {}
    if found.get('stage') == line:
        if options.allow_open_calibration:
            paper.merge(found['branch'], line,
                        f'Merge the calibration of {name}')
            _record_proved(paper)
            return
        paper.leave(
            found['branch'], 'a calibration that left targets open; a new '
            'one started from the tip of the paper')
    outcome = calibration.calibrate(paper.root, [name],
                                    calibration.CalibrateOptions(
                                        permission=options.permission,
                                        allow_unlocked=options.allow_unlocked,
                                        deliver=delivery.COMMIT,
                                        bot=options.bot),
                                    environ=paper.environ,
                                    executor=paper.executor,
                                    build_runner=paper.build_runner,
                                    git_runner=paper.git_runner,
                                    log=paper.log)
    paper.record_runs(line, outcome.run_ids)
    if outcome.voided:
        paper.voided = True
        raise _Stop('a calibration run was voided, so nothing is merged; see '
                    f'{paths.RUNS_DIR}/{calibration.REPORT_NAME}')
    side = paper.repository.branch()
    commits = [] if side == paper.branch else paper.check_branch(side)
    if side != paper.branch and not commits:
        paper.drop(side)
    if outcome.proved < outcome.total and not options.allow_open_calibration:
        if commits:
            paper.state.in_progress = {'branch': side, 'stage': line}
            paper.save()
            paper.home()
        raise _Stop(
            f'{outcome.proved} of {outcome.total} targets of the Setup of '
            f'{name} are proved. A model that cannot prove the known results '
            'of its source is not used: run auto-paper again to try again, '
            'or with --allow-open-calibration to go on without them' +
            (f' (it merges {side} as it is)' if commits else '') +
            f'. Report: {paths.RUNS_DIR}/{calibration.REPORT_NAME}')
    if commits:
        paper.merge(side, line, f'Merge the calibration of {name}')
    _record_proved(paper)


def _record_proved(paper: _Paper) -> None:
    """Keeps the Setup's targets that the audit proves after calibration."""
    paper.state.proved = sorted(
        pipeline.proved_targets(paper.root, paper.domain, paper.build_runner))
    paper.save()


def _survey_stage(paper: _Paper) -> None:
    """Stage 3 (module docstring)."""
    name = paper.domain
    if paper.state.statement:
        paper_statement.register_stage(paper)
        return
    if (paper.root / frontier.path(name)).is_file():
        if not (paper.options.survey and _survey_due(paper)):
            if paper.options.questions:
                paper.log(f'{name}: no survey runs now, so the questions of '
                          '--questions wait for one (--survey)')
            return
        found = paper.state.in_progress
        if found:
            paper.log(f'{name}: no new survey while the stage '
                      f'"{found.get("stage")}" is in progress; run auto-paper '
                      'with --survey again once it has ended')
            return
    line = f'{SURVEY} {name}'
    options = paper.options
    questions = ''
    if paper.state.questions:
        _, questions = survey.read_questions(
            paper.root, str(paper.root / paper.state.questions))
    outcome = survey.survey(paper.root,
                            name,
                            survey.SurveyOptions(
                                permission=options.permission,
                                allow_unlocked=options.allow_unlocked,
                                deliver=delivery.COMMIT,
                                bot=options.bot,
                                questions=questions),
                            environ=paper.environ,
                            executor=paper.executor,
                            git_runner=paper.git_runner,
                            log=paper.log)
    paper.record_runs(
        line, [run for run in (outcome.run_id, outcome.review_run) if run])
    if outcome.problems:
        paper.leave(outcome.branch,
                    'the survey has problems: ' + '; '.join(outcome.problems))
        raise _Stop(f'the survey of {name} on {outcome.branch} has problems, '
                    'so it was not merged:\n  ' + '\n  '.join(outcome.problems))
    paper.merge(outcome.branch, line, f'Merge the survey of {name}')
    paper_record.note_survey_review(paper.state, outcome.review)
    paper.save()


def _survey_due(paper: _Paper) -> bool:
    """Whether ``--survey`` surveys again: unless the paper merged a survey
    after its last research or solve stage, which read what a survey would
    read now."""
    kinds = [
        line.split(' ', 1)[0]
        for line in paper_record.merged_stages(paper.repository, paper.branch)
    ]
    if SURVEY not in kinds:
        return True
    last = len(kinds) - 1 - kinds[::-1].index(SURVEY)
    return any(kind in (RESEARCH, SOLVE) for kind in kinds[last + 1:])


def _challenge_stage(paper: _Paper) -> None:
    """Stage 4 (module docstring)."""
    name = paper.domain
    listed = paper_record.open_questions(paper.root, name)
    only = paper_record.statement_question(paper.state)
    if only:
        listed = [question for question in listed if question == only]
    sealed = [
        question for question in listed
        if seal.level(paper.root, f'{name}@{question}') != seal.DRAFT
    ]
    options = paper.options
    unstated = paper_record.unstated_questions(paper.root, name)
    for question in listed:
        if question in sealed or question in paper.state.skipped:
            continue
        if question in unstated:
            paper.log(f'{name}@{question}: no challenge, because its survey '
                      'found no statement to prove or refute yet')
            continue
        if options.challenges is not None and len(sealed) >= options.challenges:
            break
        paper.check_budget()
        line = f'challenge {name}@{question}'
        side = paper.side(line, f'{name}-{question}')
        outcome = challenge.auto_challenge(
            paper.root,
            name,
            question,
            challenge.ChallengeOptions(max_rounds=options.max_rounds,
                                       permission=options.permission,
                                       skip_build=options.skip_build,
                                       allow_unlocked=options.allow_unlocked,
                                       deliver=delivery.COMMIT,
                                       bot=options.bot),
            environ=paper.environ,
            executor=paper.executor,
            build_runner=paper.build_runner,
            git_runner=paper.git_runner,
            log=paper.log,
            session=paper.session)
        paper.record_runs(line, outcome.run_ids)
        if outcome.sealed:
            paper.merge(side, line, f'Merge the challenge {question}')
            sealed.append(question)
            continue
        # The runs that this command made, and no other run.
        pipeline.keep_own_runs(paper.root, paper.repository,
                               f'{paths.DOMAINS_DIR}/{name}',
                               paper.session.run_ids, paper.log)
        paper.repository.commit(
            f'Keep the draft of the challenge {question}\n\nIt was not sealed '
            'in its rounds; auto-paper leaves it on this branch.', ['.'])
        paper.state.skipped.append(question)
        paper.leave(side,
                    f'the challenge {name}@{question} is not sealed after '
                    f'{outcome.rounds} round(s): {outcome.last_objection}',
                    unit=f'{name}@{question}')


def _index_stage(paper: _Paper) -> None:
    """Stage 7 (module docstring)."""
    name = paper_runs.path(paper.domain, paper.branch)
    record = paper_record.build_record(
        paper.root, paper.repository, paper.state,
        {key: getattr(paper.options, key) for key in paper_runs.OPTION_KEYS})
    before = paper_runs.load(paper.root / name)
    changed = not before or not paper_runs.same(before, record)
    if not changed and not ledger.index_diff(paper.root):
        return
    line = paper_record.INDEX_LINE
    side = paper.side(line, f'{paper.domain}-index')
    if changed:
        (paper.root / name).parent.mkdir(parents=True, exist_ok=True)
        (paper.root / name).write_text(paper_runs.dump(record),
                                       encoding='utf-8')
        paper.repository.commit(
            f'Record the paper of {paper.domain}\n\nWhat auto-paper merged, '
            'what it left aside and why, and the runs of every stage.', [name])
    if ledger.update_index(paper.root):
        paper.repository.commit(
            'Regenerate the index of the results\n\nThe paper\'s stages '
            'changed rows of the index.', [ledger.INDEX_PATH])
    if paper.check_branch(side):
        paper.merge(side, line, 'Merge the record of the paper and the index')
    else:
        paper.drop(side)


def _final_audit(paper: _Paper) -> tuple[dict[str, str], list[str]]:
    """Audits the domain once more (module docstring).

    Returns:
        The status of each target, and one message per problem.
    """
    try:
        results = lean_audit.audit(paper.root,
                                   domains.load(paper.root, paper.domain),
                                   runner=paper.build_runner)
    except (lean_audit.FrozenFilesChangedError,
            lean_audit.LeanNotFoundError) as error:
        return {}, [f'the audit did not run: {error}']
    statuses = {result.theorem: result.status for result in results}
    problems = [
        f'{theorem or "(build)"}: {status}'
        for theorem, status in sorted(statuses.items())
        if status in _FAILING
    ]
    problems += [
        f'{theorem} was proved after the calibration and is now '
        f'{statuses.get(theorem, "not audited")}'
        for theorem in paper.state.proved
        if statuses.get(theorem) != lean_audit.PROVED
    ]
    loaded = domains.load(paper.root, paper.domain)
    for entry in paper.state.candidates:
        for claim in entry['verdicts']:
            record = research_outcome.read_record(paper.root, claim)
            if not entry['merged'] or record.get('status') not in _CHECKED:
                continue
            problems += [
                f'{target.theorem}: the result {claim} is {record["status"]}, '
                f'but its theorem is {statuses.get(target.theorem)}'
                for target in loaded.targets
                if target.unit == f'{paper.domain}:{claim}' and
                statuses.get(target.theorem) != lean_audit.PROVED
            ]
    problems += paper_solve.audit_problems(paper, statuses)
    return statuses, problems


def _finish(paper: _Paper) -> list[str]:
    """The end of a paper (module docstring). Returns its problems."""
    if delivery.at_least(paper.options.deliver, delivery.PUSH):
        if redelivery.rebase_paper(paper.repository, paper.log):
            paper.log(f'{paper.branch}: brought in {redelivery.UPSTREAM}')
    _index_stage(paper)
    problems = [
        f'the gate: {problem}'
        for problem in paper.check(paper_record.GATE_MODULES)
    ]
    problems += [
        f'frozen files: {problem}' for problem in freeze.check(paper.root)
    ]
    problems += [
        f'status: {problem}' for problem in paper_record.status(paper.root)
    ]
    _, audit = _final_audit(paper)
    problems += [f'the audit: {problem}' for problem in audit]
    return problems


def merge_command(url: str, head: str) -> str:
    """Returns the command that merges a pull request at a commit."""
    number = url.rstrip('/').rsplit('/', 1)[-1]
    return (f'gh pr merge {number} --merge --admin --match-head-commit '
            f'{head}')


def auto_paper(root: pathlib.Path,
               domain: str,
               options: PaperOptions = PaperOptions(),
               environ: Mapping[str, str] | None = None,
               executor: runner.Executor = runner.run_subprocess,
               build_runner: lean_audit.Runner = lean_audit.run_subprocess,
               git_runner: delivery.Runner = delivery.run_subprocess,
               gate: paper_record.Gate | None = paper_record.run_gate,
               log: pipeline.Log = pipeline.log_to_stderr,
               runner_factory: seal_solutions.RunnerFactory = (
                   seal_solutions.subprocess_runner),
               session: pipeline.Session | None = None) -> PaperOutcome:
    """Takes a domain from its source to its results on one branch.

    Args:
        root: Repository root.
        domain: The domain of the paper.
        options: What to run and how to deliver it.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        build_runner: Replaces Lean in tests.
        git_runner: Replaces git and gh in tests.
        gate: Runs checks of the gate on the paper's branch, or None to run
            none.
        log: Receives progress lines.
        runner_factory: Returns the runner of Lean of an audit without
            credentials (``seal_solutions``); tests replace it.
        session: The session of the command, which every attempt of it
            shares (``pipeline.Session``); a new one if None.

    Returns:
        The outcome. A paper that stopped is not complete, and running the
        command again goes on (module docstring).

    Raises:
        PipelineError: If the domain's name is not valid, the options do not
            fit, the file of questions or the statement cannot be read, the
            paper has a source and gets a statement or the other way round,
            HEAD is where a paper
            cannot start or go on, a pipeline fails, or ``origin`` has a push
            that this command did not make.
        delivery.DeliveryError: If the work tree has changes, or a git or gh
            command fails.
    """
    check_options(domain, options)
    questions = (survey.read_questions(root, options.questions)[0]
                 if options.questions else None)
    asked = (paper_statement.read(root, options.statement)
             if options.statement else None)
    pipeline.require_idle(root)
    if asked is None:
        paper_research.check_start(root, environ, options)
    repository = delivery.Repository(root, git_runner)
    if asked is not None:
        paper_statement.require_unlisted(repository, root, domain, asked[1])
    paper = _Paper(root,
                   domain,
                   options,
                   environ,
                   executor,
                   build_runner,
                   git_runner,
                   gate,
                   log,
                   repository,
                   paper_record.enter(repository, root, domain),
                   runner_factory,
                   session=pipeline.Session() if session is None else session)
    if paper.session.paper_runs is None:
        paper.session.paper_runs = frozenset(
            run for runs in paper.state.runs.values() for run in runs)
    if asked is not None:
        paper_statement.enter(paper, asked[0], asked[1])
    elif paper.state.statement and (options.source or questions or
                                    options.survey):
        raise pipeline.PipelineError(
            f'{paper.branch} is the paper of a statement, which has no '
            'source and no survey: run auto-paper without --source, '
            '--questions and --survey')
    elif options.source:
        paper.state.source = options.source
        paper.save()
    if questions:
        paper.state.questions = questions
        paper.save()
    log(f'{domain}: the paper on {paper.branch}')
    return _outcome(paper, _run(paper))


def _outcome(paper: _Paper, stopped: str) -> PaperOutcome:
    """Publishes the paper as far as its delivery asks, and returns what
    ``auto_paper`` left behind."""
    head = paper.repository.git('rev-parse', paper.branch)
    url = paper.publish(ready=not stopped, stopped=stopped)
    return PaperOutcome(
        branch=paper.branch,
        complete=not stopped,
        stopped=stopped,
        voided=paper.voided,
        merged=tuple(paper.merged),
        report=paper_record.report(paper.root, paper.repository, paper.state,
                                   stopped),
        pull_request=url,
        merge_command=merge_command(url, head) if url and not stopped else None)


def check_options(domain: str, options: PaperOptions) -> None:
    """Refuses a domain name or options that do not fit."""
    if not domains.is_valid_name(domain):
        raise pipeline.PipelineError(f'"{domain}" is not a valid domain name')
    if options.until not in UNTIL:
        raise pipeline.PipelineError(
            f'--until is one of {", ".join(UNTIL)}, not "{options.until}"')
    if options.candidates < 0 or (options.challenges is not None and
                                  options.challenges < 0):
        raise pipeline.PipelineError(
            'candidates and challenges are numbers from 0')
    if options.revise and (options.until != RESEARCH or options.statement):
        raise pipeline.PipelineError(
            'a revision is part of the research stage: --revise needs '
            f'--until {RESEARCH}, and a paper with a source')
    if options.solvers < 1 or options.solve_rounds < 0:
        raise pipeline.PipelineError(
            'solvers is a number from 1, and solve rounds a number from 0')
    if not delivery.at_least(options.deliver, delivery.COMMIT):
        raise pipeline.PipelineError(
            'a paper commits every stage: deliver is commit, push or pr')
    if options.statement and (options.source or options.questions or
                              options.survey):
        raise pipeline.PipelineError(
            'a paper that starts from a statement has no source and no '
            'survey: --statement goes without --source, --questions and '
            '--survey')


def _run(paper: _Paper) -> str:
    """Runs the stages asked for, then the end. Returns why it stopped, or
    ''."""
    stages = list(
        zip(UNTIL,
            (_setup_stage, _calibrate_stage, _survey_stage, _challenge_stage,
             paper_solve.solve_stage, paper_research.research_stage)))
    last = paper.options.until
    try:
        stages = stages[:UNTIL.index(last) + 1]
        if paper.state.statement:
            # No Researcher chooses candidates for a question that its owner
            # asked.
            stages = [(paper_stages.LITERATURE,
                       paper_statement.literature_stage),
                      *(stage for stage in stages if stage[0] != RESEARCH)]
        # The stages are the actions of a task (``paper_stages``): the
        # executor reads the pause switch before each.
        ended = executor_lib.run(paper_stages.Stages(paper, stages),
                                 paper.root,
                                 log=paper.log)
        if ended.paused:
            raise _Stop(ended.why)
        problems = _finish(paper)
        if problems:
            raise _Stop('the checks of the end fail:\n  ' +
                        '\n  '.join(problems))
    except _Stop as stop:
        paper.log(f'{paper.domain}: stopped: {stop}')
        return str(stop)
    return ''
