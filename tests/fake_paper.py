"""A paper's branch, built stage by stage, for tests of its pull request.

``TestCase`` gives a repository whose branch ``BRANCH`` takes one stage after
the other, each made on a branch of its own and merged with the line that
names it (``ci.gate.stages``). Every stage comes from its pipeline, run with
scripted agents: the Setup, the calibration, the survey, the challenge, the
claim, the solution and the seals.
"""

import contextlib
import fractions
import io
import json
import shutil
import unittest
from unittest import mock

from loopgt.core import solutions
from loopgt.pipelines import calibration
from loopgt.pipelines import challenge
from loopgt.pipelines import delivery
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.pipelines import seal_claim
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import second_review
from loopgt.pipelines import setup
from loopgt.pipelines import survey
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import scaffold
from ci.gate import commit_messages
from ci.gate import lean_lint
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import results_index
from ci.gate import review_gate
from ci.gate import run_records
from ci.gate import source_records
from ci.gate import stages
from tests import fake_repo
from tests import fake_research
from tests import fake_survey
from tests.pipelines import calibration_test
from tests.pipelines import challenge_test
from tests.pipelines import pipeline_test

BRANCH = 'paper/toy-1201-0000'
OWNER = 'owner'
QUESTION = 'worst_ratio'
CLAIM = fake_research.CLAIM
SOLUTION = solutions.claim_name(QUESTION, 'lower', fractions.Fraction(17, 12))
# The checks of gate.yml, in its order.
MODULES = (protected, commit_messages, lean_lint, review_gate, source_records,
           run_records, results_index)

_FRONTIER_PARTS = {
    'Id': f'`{QUESTION}`',
    'Question': 'How large can the ratio be?',
    'Lower bound': '1, by A. Smith (2010), Theorem 1.',
    'Upper bound': '2, by A. Smith (2010), Theorem 2.',
    'Our claims': 'None.',
    'Beyond the Setup': 'Nothing.',
}


def _quiet(message: str) -> None:
    del message  # Unused.


def second_reviewer(argv, cwd, env, stdin):
    """Plays the second Reviewer of a claim graded SUBSTANTIVE: approves."""
    del argv, env, stdin  # Unused.
    (cwd / 'results' / CLAIM / 'review.md'
    ).write_text('Second.\n\nSIGNIFICANCE: SUBSTANTIVE\nVERDICT: APPROVE\n')
    return 0


class Surveyor:
    """Plays a survey's Researcher: lists the toy domain's one question.

    Attributes:
        question: What the part "Question" of the question says.
    """

    def __init__(self, question: str = _FRONTIER_PARTS['Question']):
        self.question = question

    def __call__(self, argv, cwd, env, stdin):
        del argv, env, stdin  # Unused.
        (cwd / frontier.path('toy')).write_text(
            frontier.with_question('', 'The worst ratio', {
                **_FRONTIER_PARTS, 'Question': self.question
            }, 'Open questions on `toy`'))
        fake_repo.git(cwd, 'add', '-A')
        fake_repo.git(cwd, 'commit', '-q', '-m',
                      'Survey the open questions of toy')
        return 0


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class TestCase(fake_repo.TestCase):
    """A repository on the branch of a paper, and the stages to add to it.

    Attributes:
        base: The commit on ``main`` that the paper's branch starts from.
    """

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        # The second Reviewer's backend, the fake one under another name.
        table_file = self.root / 'agents' / 'backends.json'
        table = json.loads(table_file.read_text())
        table['backends']['other'] = table['backends']['fake']
        table_file.write_text(json.dumps(table))
        # The stand-in for Lean proves what this file lists; a stage of a
        # claim or a solution may not change it, so it names them already.
        (self.root / fake_repo.PROVED_FILE).write_text(
            f'{fake_repo.claim_names(namespaced=True)[0]}\n'
            f'{solutions.namespace("toy", SOLUTION)}.{solutions.THEOREM}\n')
        fake_repo.init_git(self.root)
        self.base = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', '-c', BRANCH)
        self._sides = 0

    def git(self, *args: str) -> str:
        """Runs git in the repository and returns its output."""
        return fake_repo.git(self.root, *args)

    def commit(self, message: str) -> str:
        """Commits every change of the work tree and returns the commit."""
        self.git('add', '-A')
        self.git('commit', '-q', '-m', message)
        return self.git('rev-parse', 'HEAD')

    def start(self, prefix: str = 'agent') -> str:
        """Starts the branch of a stage at the paper's tip; returns its name."""
        self._sides += 1
        side = f'{prefix}/stage-{self._sides}'
        self.git('switch', '-q', '-c', side)
        return side

    def merge(self, side: str, line: str) -> str:
        """Merges a stage's branch with the line that names it."""
        self.assertEqual(self.git('status', '--porcelain'), '')
        self.git('switch', '-q', BRANCH)
        self.git('merge', '-q', '--no-ff', side, '-m',
                 f'Merge a stage\n\n{line}')
        self.git('branch', '-q', '-D', side)
        return self.git('rev-parse', 'HEAD')

    def stage(self, line: str, build, prefix: str = 'agent') -> str:
        """Adds a stage: ``build`` commits it on a branch of its own.

        Args:
            line: The line that names the stage, such as
                ``LoopGT-Stage: survey toy``.
            build: Called with no argument, on the stage's branch.
            prefix: The prefix of the stage's branch.

        Returns:
            The merge commit.
        """
        side = self.start(prefix)
        build()
        return self.merge(side, line)

    def write_setup(self) -> None:
        """Has ``auto-setup`` write, review and seal the Setup, on HEAD."""
        agents = pipeline_test.ScriptedAgents(
            ['APPROVE'], modeler_action=fake_repo.write_model_sources)
        outcome = setup.auto_setup(self.root,
                                   'toy',
                                   'papers/toy.pdf',
                                   setup.SetupOptions(deliver=delivery.COMMIT),
                                   environ=fake_repo.ENVIRON,
                                   executor=fake_repo.reporting(agents),
                                   build_runner=fake_repo.lean_from_proved_file,
                                   git_runner=fake_repo.git_runner,
                                   log=_quiet)
        self.assertTrue(outcome.sealed)

    def add_setup(self) -> str:
        """Adds the Setup, written, reviewed and sealed by ``auto-setup``."""
        return self.stage(f'{stages.TRAILER}: setup toy', self.write_setup,
                          'seal')

    def add_calibration(self) -> str:
        """Adds the proofs of the Setup's targets, made by ``calibrate``."""

        def build():
            outcome = calibration.calibrate(
                self.root, ['toy'],
                calibration.CalibrateOptions(deliver=delivery.COMMIT),
                environ=fake_repo.ENVIRON,
                executor=fake_repo.reporting(calibration_test.ScriptedProver()),
                build_runner=fake_repo.lean_from_proved_file,
                git_runner=fake_repo.git_runner,
                log=_quiet)
            self.assertEqual(outcome.proved, outcome.total)

        return self.stage(f'{stages.TRAILER}: calibrate toy', build)

    def add_survey(self) -> str:
        """Adds the open questions, listed by ``auto-research --survey``.

        The survey starts on the paper's branch, makes its own ``agent/``
        branch and returns, as on ``main``.
        """
        outcome = survey.survey(self.root,
                                'toy',
                                survey.SurveyOptions(deliver=delivery.COMMIT),
                                environ=fake_repo.ENVIRON,
                                executor=fake_repo.reporting(
                                    fake_survey.with_review(Surveyor())),
                                git_runner=fake_repo.git_runner,
                                log=_quiet)
        self.assertEqual(outcome.problems, ())
        return self.merge(outcome.branch, f'{stages.TRAILER}: survey toy')

    def add_challenge(self) -> str:
        """Adds the challenge, drafted and sealed by ``auto-challenge``."""

        def build():
            outcome = challenge.auto_challenge(
                self.root,
                'toy',
                QUESTION,
                challenge.ChallengeOptions(deliver=delivery.COMMIT),
                environ=fake_repo.ENVIRON,
                executor=fake_repo.reporting(
                    challenge_test.ScriptedAgents(['APPROVE'])),
                build_runner=fake_repo.lean_from_proved_file,
                git_runner=fake_repo.git_runner,
                log=_quiet)
            self.assertTrue(outcome.sealed)

        return self.stage(f'{stages.TRAILER}: challenge toy@{QUESTION}', build,
                          'seal')

    def write_claim(self,
                    grade: str = 'INCREMENTAL',
                    status: str = 'candidate') -> None:
        """Has ``auto-research`` make a claim and its review, on HEAD.

        HEAD is on an ``agent/`` branch, which the pipeline continues.

        Args:
            grade: The grade of the approving review.
            status: The status that the Researcher writes. With another one
                than ``candidate`` the pipeline reports a problem, which
                this does not look at.
        """
        agent = fake_research.ScriptedResearcher(reviews=[('APPROVE', grade)],
                                                 namespaced=True,
                                                 status=status)
        outcomes = research.auto_research(
            self.root,
            'toy',
            research_outcome.ResearchOptions(deliver=delivery.COMMIT),
            environ=fake_repo.ENVIRON,
            executor=fake_repo.reporting(agent),
            git_runner=fake_repo.git_runner,
            log=_quiet)
        if status == 'candidate':
            self.assertEqual(outcomes[0].problems, ())

    def add_claim(self, grade: str = 'INCREMENTAL') -> str:
        """Adds a claim and its approving review, made by ``auto-research``."""
        return self.stage(f'{stages.TRAILER}: research toy:{CLAIM}',
                          lambda: self.write_claim(grade))

    def add_claim_seal(self) -> str:
        """Adds the seal of the claim, made by ``seal-claim``."""

        def build():
            outcome = seal_claim.seal_claim(
                self.root,
                CLAIM,
                delivery.COMMIT,
                build_runner=fake_repo.lean_from_proved_file,
                git_runner=fake_repo.git_runner,
                log=_quiet,
                second_reviewer=second_review.Reviewer(
                    environ={
                        **fake_repo.ENVIRON, 'LOOPGT_BACKEND_SECOND_REVIEWER':
                            'other'
                    },
                    executor=fake_repo.reporting(second_reviewer,
                                                 model='gpt-6-astra')))
            self.assertTrue(outcome.holds, outcome.reason)

        return self.stage(f'{stages.TRAILER}: seal toy:{CLAIM}', build, 'seal')

    def add_solution(self, value: str = '17/12') -> str:
        """Adds a solution of the challenge, as ``new-solution`` writes it."""
        claim = solutions.claim_name(QUESTION, 'lower',
                                     solutions.parse_value(value))

        def build():
            scaffold.new_solution(self.root, QUESTION, 'lower', value,
                                  'some agent 1.0', 'some-model')
            self.commit(f'Solve {QUESTION}: lower bound {value}')

        return self.stage(f'{stages.TRAILER}: solve toy:{claim}', build)

    def add_solution_seal(self) -> str:
        """Adds the seal of the solution, made by ``seal-solutions``."""

        def build():
            outcome = seal_solutions.seal_solutions(
                self.root,
                delivery.COMMIT,
                runner_factory=lambda env: fake_repo.lean_from_proved_file,
                git_runner=fake_repo.git_runner,
                environ={'PATH': '/usr/bin'},
                log=_quiet)
            self.assertEqual(outcome.sealed, (f'toy:{SOLUTION}',))

        return self.stage(f'{stages.TRAILER}: seal toy:{SOLUTION}', build,
                          'seal')

    def add_paper(self) -> None:
        """Adds every stage of a paper, in the order they depend on."""
        self.add_setup()
        self.add_calibration()
        self.add_survey()
        self.add_challenge()
        self.add_claim()
        self.add_claim_seal()
        self.add_solution()
        self.add_solution_seal()
        self.assertFalse(ledger.update_index(self.root))

    def plan(self) -> stages.Plan:
        """Returns how the gate reads the pull request."""
        return stages.plan(self.root, self.base, 'HEAD',
                           maintainers.rules(BRANCH, OWNER, frozenset({OWNER})))

    def gate(
        self,
        module,
        branch: str = BRANCH,
        author: str = OWNER,
        more: tuple[str, ...] = ()) -> tuple[int, str]:
        """Runs one check of gate.yml on the pull request.

        Args:
            module: One of ``MODULES``.
            branch: The pull request's branch.
            author: The login of its author; ``OWNER`` is the maintainer.
            more: Arguments that follow these, such as ``--summary``; a
                later ``--head`` replaces the pull request's.

        Returns:
            The exit code and what the check printed.
        """
        arguments = ['--root', str(self.root)]
        if module is protected:
            arguments.append('changed')
        arguments += [
            '--base', self.base, '--head', 'HEAD', '--branch', branch,
            '--author', author, *more
        ]
        output = io.StringIO()
        with contextlib.redirect_stdout(output), mock.patch.object(
                maintainers, 'load', return_value=frozenset({OWNER})):
            code = module.main(arguments)
        return code, output.getvalue()

    def failures(self, branch: str = BRANCH, author: str = OWNER) -> list[str]:
        """Returns the ``FAIL`` lines of all checks of gate.yml."""
        found = []
        for module in MODULES:
            code, output = self.gate(module, branch, author)
            lines = [line for line in output.splitlines() if 'FAIL' in line]
            self.assertEqual(bool(code), bool(lines), output)
            found.extend(lines)
        return found
