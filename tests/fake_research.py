"""Scripted agents and a test case for the research pipeline's tests."""

import json

from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.records import unit_runs
from tests import fake_repo

CLAIM = 'better_bound'
RESULT = f'results/{CLAIM}'
OLD_RESEARCH_RUN = '20261121T000000Z-researcher-fake-0000'
CHECKPOINT = 'notes/checkpoint_toy.md'
REVIEW_BODY = 'Looks right.\n\n## Unverified sources\n\nnone'
REFUTATION = ('## Counterexample\n\nnone found\n\nHYPOTHESES: satisfied\n'
              'REFUTATION: none\n')


def refute(cwd, text=REFUTATION):
    """Plays the refuter: writes its report on the claim."""
    (cwd / RESULT).mkdir(parents=True, exist_ok=True)
    (cwd / RESULT / 'review_refutation.md').write_text(text)


def review_and_commit(root, research_run, verdict, grade, body='Looks right.'):
    """Has the claim reviewed and commits the review and its bookkeeping."""
    review = fake_repo.review(root,
                              f'toy:{CLAIM}',
                              verdict,
                              significance=grade,
                              body=body)
    status = 'rejected' if verdict == 'REJECT' else 'candidate'
    if not (root / RESULT / 'sources.json').exists():
        fake_repo.write_sources(root / RESULT)
    (root / RESULT / 'result.json').write_text(
        fake_repo.result_record(verdict, research_run, review.run_id, grade or
                                None, status))
    fake_repo.git(root, 'add', '-A')
    fake_repo.git(root, 'commit', '-q', '-m', 'Review.')


class ScriptedRound:
    """Plays both runs of a round: the Researcher's and then the Reviewer's.

    The refuter, which runs before the Reviewer, writes ``REFUTATION``
    unless ``refutation`` says otherwise.

    Attributes:
        tasks: The prompt of each Researcher run.
        envs: The environment of each Researcher run.
        refutations: The prompt of each refuter run.
        reviews: The prompt of each Reviewer run.
        review_envs: The environment of each Reviewer run.
    """

    def __init__(self,
                 review_exit_code=0,
                 during_review=None,
                 refutation=REFUTATION,
                 refuter_exit_code=0,
                 during_refutation=None):
        """Initializes the stand-in.

        Args:
            review_exit_code: The Reviewer's exit code.
            during_review: What the Reviewer does, given the root, after it
                wrote its review.
            refutation: The refuter's report; '' to write none.
            refuter_exit_code: The refuter's exit code.
            during_refutation: What the refuter does, given the root, after
                it wrote its report.
        """
        self._review_exit_code = review_exit_code
        self._during_review = during_review
        self._refutation = refutation
        self._refuter_exit_code = refuter_exit_code
        self._during_refutation = during_refutation
        self.tasks = []
        self.envs = []
        self.refutations = []
        self.reviews = []
        self.review_envs = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        if env['LOOPGT_ROLE'] == 'explorer':
            self.refutations.append(prompt)
            if self._refutation:
                refute(cwd, self._refutation)
            if self._during_refutation:
                self._during_refutation(cwd)
            return self._refuter_exit_code
        if env['LOOPGT_ROLE'] == 'reviewer':
            self.reviews.append(prompt)
            self.review_envs.append(dict(env))
            text = self.review_text()
            if text:
                (cwd / RESULT / 'review.md').write_text(text)
            if self._during_review:
                self._during_review(cwd)
            return self._review_exit_code
        self.tasks.append(prompt)
        self.envs.append(dict(env))
        return self.research(cwd, env['LOOPGT_RUN_DIR'].split('/')[-1])

    def research(self, cwd, run_id):
        """Plays the Researcher and returns its exit code."""
        raise NotImplementedError

    def review_text(self):
        """Returns the review of the current round; '' to write none."""
        raise NotImplementedError


class ScriptedResearcher(ScriptedRound):
    """Writes a claim and commits it; the Reviewer then reviews it."""

    def __init__(self,
                 verdict='REVISE',
                 commit=True,
                 own_run=True,
                 reviews=None,
                 review_body=REVIEW_BODY,
                 summary=None,
                 during_research=None,
                 namespaced=False,
                 status='candidate',
                 **options):
        """Initializes the stand-in.

        Args:
            verdict: The verdict of every review, graded SUBSTANTIVE.
            commit: Whether the run commits anything.
            own_run: Whether the record names this run as research_run.
            reviews: (verdict, grade) of each run in turn, instead of
                ``verdict``; the last one repeats. An empty verdict writes
                no review.
            review_body: The text of every review before its grade.
            summary: What each run writes to summary.md, if not None.
            during_research: What the Researcher does, given the root, after
                its commit.
            namespaced: Whether the claim's names are in its own namespace,
                as the strict rules of the gate require.
            status: The status that the Researcher gives its result.
            **options: See ``ScriptedRound``.
        """
        super().__init__(**options)
        self._reviews = reviews or [(verdict, 'SUBSTANTIVE')]
        self._commit = commit
        self._own_run = own_run
        self._review_body = review_body
        self._summary = summary
        self._during_research = during_research
        self._namespaced = namespaced
        self._status = status

    def research(self, cwd, run_id):
        if not self._commit:
            return 0
        fake_repo.write_claim(cwd, namespaced=self._namespaced)
        (cwd / RESULT).mkdir(parents=True, exist_ok=True)
        (cwd / RESULT /
         'claim.md').write_text(f'A better bound, round {len(self.tasks)}.\n')
        (cwd / RESULT / 'result.json').write_text(
            fake_repo.result_record(
                None,
                run_id if self._own_run else OLD_RESEARCH_RUN,
                status=self._status,
                namespaced=self._namespaced))
        if not (cwd / RESULT / 'sources.json').exists():
            fake_repo.write_sources(cwd / RESULT)
        if self._summary is not None:
            (cwd / RESULT / 'summary.md').write_text(self._summary)
        fake_repo.git(cwd, 'add', '-A')
        fake_repo.git(cwd, 'commit', '-q', '-m', 'Research.')
        if self._during_research:
            self._during_research(cwd)
        return 0

    def review_text(self):
        number = len(self.reviews)
        verdict, grade = self._reviews[min(number, len(self._reviews)) - 1]
        if not verdict:
            return ''
        grade = f'SIGNIFICANCE: {grade}\n' if grade else ''
        # Like a real review, each round's review differs from the last.
        return (f'Review {number}.\n\n{self._review_body}\n\n{grade}'
                f'VERDICT: {verdict}\n')


class ScriptedReReview(ScriptedRound):
    """Asks for a new review of the claim without changing it."""

    def __init__(self, grade='KNOWN', change_claim=False, **options):
        super().__init__(**options)
        self._grade = grade
        self._change_claim = change_claim

    def research(self, cwd, run_id):
        record = json.loads((cwd / RESULT / 'result.json').read_text())
        record.update(status='candidate', research_run=run_id)
        (cwd / RESULT / 'result.json').write_text(json.dumps(record))
        (cwd / RESULT / 'response.md').write_text('Review it again.\n')
        if self._change_claim:
            (cwd / RESULT / 'claim.md').write_text('A stronger bound.\n')
        fake_repo.git(cwd, 'add', '-A')
        fake_repo.git(cwd, 'commit', '-q', '-m', 'Ask for a new review.')
        return 0

    def review_text(self):
        return (f'{REVIEW_BODY}\n\nSIGNIFICANCE: {self._grade}\n'
                'VERDICT: APPROVE\n')


class InterruptedResearcher:
    """Ends before its first commit, like a run whose background work stopped.

    Attributes:
        tasks: The prompt of each run.
    """

    def __init__(self,
                 exit_code=0,
                 claim=True,
                 checkpoint=True,
                 touch_frozen=False):
        """Initializes the stand-in.

        Args:
            exit_code: The agent's exit code.
            claim: Whether it leaves the claim uncommitted in the work tree.
            checkpoint: Whether it writes a checkpoint in notes/.
            touch_frozen: Whether it also changes a frozen file.
        """
        self._exit_code = exit_code
        self._claim = claim
        self._checkpoint = checkpoint
        self._touch_frozen = touch_frozen
        self.tasks = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.tasks.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        if self._claim:
            fake_repo.write_claim(cwd)
            (cwd / RESULT).mkdir(parents=True, exist_ok=True)
            (cwd / RESULT / 'claim.md').write_text('A better bound.\n')
        if self._checkpoint:
            (cwd / 'notes').mkdir(exist_ok=True)
            (cwd / CHECKPOINT).write_text('Open: the review.\n')
        if self._touch_frozen:
            # The file is read-only; replacing it changes it all the same.
            (cwd / 'verifier.py').unlink()
            (cwd / 'verifier.py').write_text('# changed\n')
        return self._exit_code


class NoClaimResearcher:
    """Drops every candidate and ends its final message with a given line.

    Attributes:
        tasks: The prompt of each run.
    """

    def __init__(self,
                 line=interruption.NO_CLAIM_LINE,
                 exit_code=0,
                 claim=False,
                 checkpoint=True):
        """Initializes the stand-in.

        Args:
            line: The last line of its final message.
            exit_code: The agent's exit code.
            claim: Whether it also leaves a claim uncommitted.
            checkpoint: Whether it writes a checkpoint in notes/.
        """
        self._line = line
        self._exit_code = exit_code
        self._claim = claim
        self._checkpoint = checkpoint
        self.tasks = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        run_dir = cwd / env['LOOPGT_RUN_DIR']
        self.tasks.append((run_dir / 'prompt.md').read_text())
        (cwd / 'notes').mkdir(exist_ok=True)
        if self._checkpoint:
            (cwd / CHECKPOINT).write_text('Every candidate dropped.\n')
        (cwd / interruption.no_claim_notes(run_dir.name)).write_text(
            'Candidate 1 is known; candidates 2 and 3 fail for n = 2.\n')
        if self._claim:
            fake_repo.write_claim(cwd)
        # What the runner copies from a headless agent's standard output.
        (run_dir / run_record.OUTPUT_NAME
        ).write_text(f'No candidate survived.\n\n{self._line}\n')
        return self._exit_code


class InOrder:
    """Plays the given agents one round each; the last one repeats.

    Attributes:
        runs: How many Researcher runs there were.
    """

    def __init__(self, *agents):
        self._agents = agents
        self.runs = 0

    def __call__(self, argv, cwd, env, stdin):
        if env['LOOPGT_ROLE'] == 'researcher':
            self.runs += 1
        agent = self._agents[min(self.runs, len(self._agents)) - 1]
        return agent(argv, cwd, env, stdin)


class TestCase(fake_repo.TestCase):
    """A repository with a sealed Setup, on main."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        review_run = fake_repo.review(self.root, 'toy').run_id
        seal.seal(self.root, 'toy', review_run, skip_build=True)
        fake_repo.init_git(self.root)

    def research(self, agent, deliver=delivery.NONE, **options):
        """Runs the pipeline with a scripted agent."""
        return research.auto_research(self.root,
                                      'toy',
                                      research_outcome.ResearchOptions(
                                          deliver=deliver, **options),
                                      environ=fake_repo.ENVIRON,
                                      executor=agent,
                                      git_runner=fake_repo.git_runner,
                                      log=lambda message: None)

    def research_one(self, agent, deliver=delivery.NONE, **options):
        """Runs the pipeline and expects exactly one candidate."""
        outcomes = self.research(agent, deliver, **options)
        self.assertEqual(len(outcomes), 1)
        return outcomes[0]

    def current_branch(self):
        """Returns the branch HEAD is on."""
        return fake_repo.git(self.root, 'branch', '--show-current')

    def agent_branches(self):
        """Lists the agent/ branches."""
        return fake_repo.git(self.root, 'branch', '--list', '--format',
                             '%(refname:short)', 'agent/*').split()


class ReviewTestCase(TestCase):
    """Rounds of research, with what they leave in the repository."""

    def git(self, *args):
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def record(self):
        """Returns the claim's result.json."""
        return json.loads((self.root / RESULT / 'result.json').read_text())

    def summary(self):
        """Returns the claim's summary.md."""
        return (self.root / RESULT / 'summary.md').read_text()

    def subjects(self):
        """Returns the subjects of the branch's commits, oldest first."""
        return self.git('log', '--reverse', '--format=%s',
                        'main..HEAD').splitlines()

    def run_ids(self, role):
        """Returns the runs of a role on the claim's rounds, oldest first."""
        return sorted(path.name
                      for path in (self.root / 'runs').iterdir()
                      if f'-{role}-' in path.name)

    def wait(self, agent, reason, deliver=delivery.PR, **options):
        """Runs a round that ends without a review and returns its outcome."""
        recorder = fake_repo.RecordingRunner()
        outcomes = research.auto_research(self.root,
                                          'toy',
                                          research_outcome.ResearchOptions(
                                              deliver=deliver, **options),
                                          environ=fake_repo.ENVIRON,
                                          executor=agent,
                                          git_runner=recorder,
                                          log=lambda message: None)
        outcome = outcomes[-1]
        self.assertEqual(outcome.waiting, CLAIM)
        self.assertIsNone(outcome.review_run)
        self.assertEqual(outcome.verdicts, {CLAIM: None})
        self.assertEqual(outcome.statuses, {CLAIM: 'candidate'})
        self.assertFalse(research_outcome.goes_on(outcome))
        # Nothing is delivered.
        self.assertFalse(outcome.delivered.pushed)
        self.assertEqual([
            argv for argv, _ in recorder.remote_calls()
            if argv[:3] != ['gh', 'pr', 'list']
        ], [])
        self.assertEqual(len(outcome.next_steps), 1)
        self.assertRegex(outcome.next_steps[0], reason)
        return outcome

    def finish(self, agent, deliver=delivery.PR, **options):
        """Runs on a waiting round and expects only the Reviewer to run."""
        researchers = self.run_ids('researcher')
        outcome = self.research_one(agent, deliver, **options)
        self.assertEqual(self.run_ids('researcher'), researchers)
        self.assertEqual(agent.tasks, [])
        self.assertIsNone(outcome.waiting)
        return outcome


def refuter_run(root):
    """Returns the last refuter run that the claim's record of runs has."""
    entries = unit_runs.parse((root / RESULT / 'runs.json').read_text())
    return [
        entry['run_id'] for entry in entries if entry['role'] == 'explorer'
    ][-1]
