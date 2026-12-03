"""A stand-in for the Reviewer of a survey (``survey_review``)."""

import json
import re

from loopgt.pipelines import survey_review
from loopgt.records import frontier

# What the task of the Reviewer of a survey says first.
_DOMAIN = re.compile(r'Domain: (\w+)\. This run reviews a survey')


class SurveyReviewer:
    """Keeps every question, in the order it is given, or as told.

    Attributes:
        given: The ids of each run's file, in the order it was given.
        trees: The work tree of each run.
        tasks: The prompt of each run.
    """

    def __init__(self,
                 order=None,
                 drop=None,
                 text=None,
                 during=None,
                 exit_code=0):
        """Initializes the stand-in.

        Args:
            order: The ids it keeps, in its order; those it is given if None.
            drop: The ids it drops, with their reasons.
            text: A review to write in place of its own.
            during: What it does, given its work tree, after it wrote it.
            exit_code: The agent's exit code.
        """
        self._order = order
        self._drop = drop or {}
        self._text = text
        self._during = during
        self._exit_code = exit_code
        self.given = []
        self.trees = []
        self.tasks = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        self.tasks.append(prompt)
        self.trees.append(cwd)
        domain = _DOMAIN.search(prompt).group(1)
        text = (cwd / frontier.path(domain)).read_text()
        given = [found for _, found in frontier.ids(text)]
        self.given.append(given)
        order = self._order if self._order is not None else given
        entries = [{
            'id': found,
            'verdict': survey_review.KEEP
        } for found in order if found not in self._drop]
        entries += [{
            'id': found,
            'verdict': survey_review.DROP,
            'reason': reason
        } for found, reason in self._drop.items()]
        review = self._text if self._text is not None else (
            f'# Review of the survey of {domain}\n\n'
            f'## {survey_review.ORDER_HEADING}\n\n```json\n'
            f'{json.dumps(entries, indent=2)}\n```\n')
        (cwd / frontier.review_path(domain)).write_text(review)
        if self._during:
            self._during(cwd)
        return self._exit_code


def with_review(agent, reviewer=None):
    """Returns an executor that plays a survey's Reviewer, and ``agent`` for
    every other run; its attribute ``reviewer`` is the Reviewer."""
    reviewer = reviewer or SurveyReviewer()

    def executor(argv, cwd, env, stdin):
        if env['LOOPGT_ROLE'] == survey_review.ROLE:
            return reviewer(argv, cwd, env, stdin)
        return agent(argv, cwd, env, stdin)

    executor.reviewer = reviewer
    return executor
