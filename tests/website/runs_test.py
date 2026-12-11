"""Tests for the runs on the pages of a result and of a model."""

import hashlib
import pathlib
import re
import unittest

from loopgt.records import paper_runs
from loopgt.records import statement
from loopgt.records import unit_runs
from loopgt.website import build
from loopgt.website import wording
from tests.records import paper_runs_test
from tests.records import unit_runs_test
from tests import website_fixture as fixture

_RESULT = 'results/better_bound'


def _text(html: str) -> str:
    """Returns the text of a page, without its markup."""
    return ' '.join(re.sub(r'<[^>]*>', ' ', html).split())


def _runs(html: str) -> str:
    """Returns the text of the section of the runs."""
    found = re.search(r'<section id="runs".*?</section>', html, re.S)
    return _text(found.group(0)) if found else ''


class RolesTest(unittest.TestCase):
    """The names of the roles."""

    def test_every_role_of_the_repository_has_a_name(self):
        roles = pathlib.Path(__file__).resolve().parents[2] / 'agents' / 'roles'
        self.assertEqual(sorted(path.stem for path in roles.glob('*.md')),
                         sorted(wording.RUN_ROLES))


class RunsTest(fixture.SiteTestCase):
    """The pages show the record of runs, and what it does not record."""

    def test_result_page_shows_recorded_requested_and_stated_runs(self):
        recorded = unit_runs_test.entry(
            fixture.RESEARCH_RUN,
            role='researcher',
            backend='codex',
            model='gpt-6.2-sol',
            user_config_not_kept_out=['instructions', 'environment'],
            tokens={
                'input_tokens': 1200,
                'output_tokens': 34
            })
        stated = unit_runs_test.entry(fixture.REVIEW_RUN,
                                      round=2,
                                      backend_version=None,
                                      model_source='stated',
                                      effort=None,
                                      user_config_not_kept_out=None,
                                      tokens=None)
        requested = unit_runs_test.entry('20261121T120000Z-explorer-codex-0b0b',
                                         model='gpt-6.2-astra',
                                         model_source='requested',
                                         user_config_not_kept_out=[],
                                         tokens=None)
        self.commit({
            f'{_RESULT}/runs.json':
                unit_runs.dump([recorded, stated, requested])
        })
        shown = _runs(build.files(self.corpus())[f'{_RESULT}.html'])
        for words in (
                'Every agent run that contributed to this result',
                f'Researcher, round 1 {fixture.RESEARCH_RUN} codex 2.1.332 '
                'gpt-6.2-sol high personal instructions and shell '
                'environment 2026-11-27 10:00 30 minutes input 1,200, '
                'output 34 completed',
                f'Reviewer, round 2 {fixture.REVIEW_RUN} prompt · final '
                'message claude-code not '
                'recorded claude-fable-5-2 stated not recorded not recorded '
                '2026-11-27 10:00 30 minutes not recorded completed',
                'Explorer, round 1 20261121T120000Z-explorer-codex-0b0b codex '
                '2.1.332 '
                'gpt-6.2-astra requested high nothing 2026-11-27'):
            self.assertIn(words, shown)
        self.assertIn('Not kept out', shown)

    def test_model_page_shows_its_runs_and_nothing_without_a_record(self):
        modeler = unit_runs_test.entry('20261127T090000Z-modeler-codex-1a2b',
                                       round=None,
                                       user_config_not_kept_out=[])
        files = build.files(self.corpus())
        self.assertEqual(_runs(files['models/toy.html']), '')
        self.commit({'domains/toy/runs.json': unit_runs.dump([modeler])})
        shown = _runs(build.files(self.corpus())['models/toy.html'])
        self.assertIn('Every agent run that contributed to this model', shown)
        self.assertIn('Modeler 20261127T090000Z-modeler-codex-1a2b codex',
                      shown)
        self.assertIn('codex 2.1.332 claude-fable-5-2 high nothing', shown)
        self.assertNotIn('round', shown.split('Modeler', 1)[1])

    def test_a_run_links_its_published_files(self):
        corpus = self.corpus()
        page = build.files(corpus)[f'{_RESULT}.html']
        section = re.search(r'<section id="runs".*?</section>', page,
                            re.S).group(0)
        base = (f'https://github.com/vectorsss/LoopGT/blob/{corpus.head.hash}/'
                f'{_RESULT}/runs/{fixture.REVIEW_RUN}')
        self.assertIn(f'<a href="{base}/prompt.md">prompt</a>', section)
        self.assertIn(f'<a href="{base}/output.txt">final message</a>', section)
        # A run without published files links none.
        self.assertNotIn(f'runs/{fixture.RESEARCH_RUN}/', section)

    def test_the_model_page_shows_the_record_of_a_paper(self):
        record = paper_runs_test.record()
        self.commit({
            'domains/toy/paper_runs/toy-1202-1000.json': paper_runs.dump(record)
        })
        page = build.files(self.corpus())['models/toy.html']
        found = re.search(r'<section id="papers".*?</section>', page, re.S)
        shown = _text(found.group(0))
        for words in ('Built by auto-paper', 'paper/toy-1202-1000',
                      '2026-12-02', 'Source: toy.pdf',
                      '1 of 1 stage merged, 1 agent run', 'Not merged',
                      'better_bound : APPROVE, KNOWN.', 'The claim',
                      'The review', 'Left aside',
                      'toy@worst_ratio : not sealed',
                      'Questions whose challenge was not sealed: worst_ratio'):
            self.assertIn(words, shown)

    def test_a_paper_links_the_statement_that_the_model_keeps(self):
        question = 'toy_tree_games'
        kept = statement.path('toy', question)
        public = ('# Tree games\n\n## Question\n\nHow bad can it be?\n\n'
                  '## Definitions\n\nA tree game.\n\n## Answered when\n\n'
                  'A better bound.\n')
        record = paper_runs_test.record()
        record['source'] = {
            'name': statement.file_name(question),
            'sha256': hashlib.sha256(public.encode()).hexdigest(),
            'description': None
        }
        self.commit({
            'domains/toy/paper_runs/toy-1202-1000.json':
                paper_runs.dump(record),
            kept:
                public,
        })
        corpus = self.corpus()
        files = build.files(corpus)
        address = (f'https://github.com/vectorsss/LoopGT/blob/'
                   f'{corpus.head.hash}/{kept}')
        self.assertIn(
            f'<a href="{address}"><code>{statement.file_name(question)}'
            '</code></a>', files['models/toy.html'])
        # The question's page leads to it too.
        self.assertIn(
            f'<dt>{wording.QUESTION_STATEMENT}</dt><dd><a href="{address}">',
            files[f'questions/{question}.html'])
        # A file with another text is not the one that the record names.
        self.commit({kept: public + '\nMore.\n'})
        page = build.files(self.corpus())['models/toy.html']
        self.assertIn(f'Source: {statement.file_name(question)}', _text(page))
        self.assertNotIn(f'/{kept}"', page)

    def test_a_question_of_a_survey_has_no_statement(self):
        page = build.files(self.corpus())['questions/toy_tree_games.html']
        self.assertNotIn(wording.QUESTION_STATEMENT, _text(page))
