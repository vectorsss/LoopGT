"""Tests for the pages of loopgt.website, from a small repository."""

import contextlib
import html
import io
import json
import os
import pathlib
import posixpath
import re
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree

from loopgt import cli
from loopgt.core import seal
from loopgt.website import build
from loopgt.website import corpus
from loopgt.website import gitlog
from loopgt.website import history
from loopgt.website import layout
from loopgt.website import links
from loopgt.website import models
from loopgt.website import relations
from loopgt.website import results
from loopgt.website import search_index
from loopgt.website import wording
from tests import git_fixture
from tests import website_fixture as fixture

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
_PACKAGE = _REPO_ROOT / 'loopgt' / 'website'
_SCRIPT = _PACKAGE / 'static' / 'site.js'

_MODEL = 'papers/alpha-beta-the-toy-game.html'
_TREES = 'papers/gamma-the-ratio-of-trees.html'
_QUESTION = 'papers/delta-a-question.html'
_OLDER = 'papers/epsilon-an-older-result.html'
_RESULT = 'results/better_bound.html'


def _text(page: str) -> str:
    """Returns the text of a page, without its markup; a place where a
    line may break, ``<wbr>``, is no space."""
    page = page.replace('<wbr>', '')
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


def _description(page: str) -> str:
    """Returns what a page says about itself to search engines."""
    found = re.search(r'<meta name="description" content="([^"]*)">', page)
    return html.unescape(found[1])


class _SiteTestCase(fixture.SiteTestCase):
    """A repository with everything the site can show."""

    def _files(self) -> dict[str, str]:
        return build.files(self.corpus())


class LabelTest(unittest.TestCase):
    """The fixed words for a use of a source record."""

    def test_each_relation(self):
        use = fixture.use
        for found, label, value in ((use('model', 'p'), 'Model', ''),
                                    (use('lower_bound',
                                         'p',
                                         '1',
                                         improved_to='> 2'), 'Bound advanced',
                                     'lower bound 1, improved to > 2'),
                                    (use('upper_bound',
                                         'p',
                                         '2',
                                         improved_to='1'), 'Bound advanced',
                                     'upper bound 2, improved to 1'),
                                    (use('lower_bound', 'p',
                                         '1'), 'Bound cited',
                                     'lower bound 1'), (use('upper_bound',
                                                            'p'), 'Bound cited',
                                                        'upper bound'),
                                    (use('poses_question', 'p',
                                         answered='full'), 'Question answered',
                                     ''), (use('poses_question',
                                               'p',
                                               answered='part'),
                                           'Question answered in part', ''),
                                    (use('poses_question',
                                         'p'), 'Question cited',
                                     ''), (use('contains_result',
                                               'p'), wording.CONTAINS,
                                           ''), (use('construction', 'p', 'x'),
                                                 'Construction used', 'x')):
            with self.subTest(use=found):
                self.assertEqual(relations.label(found), label)
                self.assertIn(label, wording.RELATIONS)
                self.assertEqual(relations.value(found), value)
        self.assertIsNone(relations.label(use('related', 'p')))

    def test_describe(self):
        record = fixture.better_bound_sources()[1]
        self.assertEqual(
            relations.describe(record),
            'Bound advanced: lower bound 13/9, improved to > 59/40, Theorem '
            '1.1; Question answered in part: Section 6')


class PaperPageTest(_SiteTestCase):
    """The page of a paper."""

    def _page(self, path: str) -> str:
        return _text(self._files()[path])

    def test_a_full_name_where_there_is_one(self):
        page = self._page(_MODEL)
        self.assertIn('Ada Alpha, B. Beta · Journal of Bounds 1', page)
        self.assertIn('Authors Ada Alpha, B. Beta', page)
        self.assertIn('Papers / Alpha and Beta (2005)', page)
        self.assertIn('Ada Alpha, B. Beta', self._page('papers.html'))

    def test_the_source_of_a_model(self):
        page = self._page(_MODEL)
        for words in (
                'Source of the model toy', 'Reproduced in Lean: 1 of 2',
                'Stmt_firstBound is Theorem 1: a < b for every game.'.replace(
                    '<', '&lt;'), 'New results that start from this paper: 1',
                'Results graded known: 1', 'Not graded yet: 1',
                'Findings about this paper: 3', 'Unstated assumptions, 2',
                'Open questions on this model: 2', '3 listed: 2 open',
                'Trees: a better bound', 'Construction used: Theorem 2',
                'Bound cited: Theorem 1: upper bound 5/2',
                'Cited on this site by 1 model and 3 results'):
            self.assertIn(words, page)

    def test_what_a_result_does_with_other_papers(self):
        page = self._page(_MODEL)
        self.assertIn(
            'Bound advanced Gamma (2026) : Theorem 1.1: lower bound 13/9, '
            'improved to &gt; 59/40', page)
        self.assertIn('Question answered Delta (2010) : Section 7', page)
        self.assertIn('Question answered in part Gamma (2026) : Section 6',
                      page)
        self.assertIn(
            'Épsilon (2010) Contains this result, at least in part · Not read '
            'in full', _text(page))

    def test_each_relation_with_its_place_and_value(self):
        for path, expected in ((_TREES,
                                ('Bound advanced: 1', 'Theorem 1.1',
                                 'lower bound 13/9, improved to &gt; 59/40',
                                 'Question answered in part', 'Section 6')),
                               (_QUESTION, ('Question answered: 1', 'Section 7',
                                            'Question cited: 1', 'Section 8')),
                               (_OLDER, ('1 claim it already contains in part',
                                         'Example 5.4'))):
            page = self._page(path)
            for words in expected:
                with self.subTest(path=path, words=words):
                    self.assertIn(words, page)

    def test_a_heading_says_no_more_than_its_rows(self):
        trees, question = self._page(_TREES), self._page(_QUESTION)
        self.assertIn('Question answered in part: 1', trees)
        self.assertIn('1 question answered in part', trees)
        self.assertNotIn('Question answered: 1', trees)
        self.assertNotRegex(trees, r'1 question answered(?! in part)')
        self.assertIn('Question answered: 1', question)
        self.assertNotIn('Question answered in part: 1', question)

    def test_a_published_version_comes_first(self):
        page = self._page(_TREES)
        self.assertIn('Journal of Trees 1, 2026 Not read', page)
        self.assertLess(page.index('Journal of Trees 1'),
                        page.index('Some preprint server, 2023'))
        self.assertIn('doi:10.1000/trees', page)
        self.assertIn('Read in full by the agents', page)

    def test_a_paper_that_was_not_read_says_so_where_it_is_listed(self):
        files = self._files()
        for path in (_OLDER, _MODEL, 'papers.html', _RESULT):
            self.assertIn('Abstract only was read', files[path], path)
        # In the picture, where the words can stand on two lines.
        self.assertIn(
            'Contains this result, at least in part · Not read in full',
            _text(files[_MODEL]))

    def test_a_rejected_result_is_not_shown_as_one(self):
        files = self._files()
        self.assertNotIn('bad_claim', files[_MODEL])
        self.assertNotIn('bad_claim', files['index.html'])
        self.assertIn('Rejected: 1', _text(files['results.html']))
        self.assertIn('Rejected by its review', files['results/bad_claim.html'])

    def test_the_picture(self):
        page = self._files()[_MODEL]
        # The first picture of the page is the name of the site, in its header.
        start = page.index('<svg', page.index('</header>'))
        picture = page[start:page.index('</svg>', start)]
        for words in ('1 of 2 statements', 'Trees: a better bound',
                      'Gamma (2026)', 'Delta (2010)', 'Contains this result',
                      'href="../results/better_bound.html"'):
            self.assertIn(words, picture)
        xml.etree.ElementTree.fromstring(f'{picture}</svg>')

    def test_without_the_optional_fields(self):
        records = fixture.better_bound_sources()
        for record in records:
            for use in record['uses']:
                use.pop('improved_to', None)
                use.pop('answered', None)
        self.commit({
            'results/better_bound/sources.json': fixture.sources_json(*records)
        })
        page = self._page(_TREES)
        self.assertIn('Bound cited: 1', page)
        self.assertIn('Question cited: 1', page)
        self.assertNotIn('Bound advanced', page)
        self.assertNotIn('Question answered', page)


class ResultPageTest(_SiteTestCase):
    """The page of a result."""

    def test_statement_and_verification(self):
        page = self._files()[_RESULT]
        shown = _text(page)
        for words in ('Trees: a better bound', 'Proved in Lean, L1',
                      'Statement reviewed by an agent, not a human',
                      'Graded incremental', 'Sealed 2026-11-23',
                      'says n*pi/(a*b) &lt; 1.', 'claude-code, some-model',
                      'Review rounds 2',
                      'Every link points at the sealed commit.'):
            self.assertIn(words, shown)
        self.assertIn('<pre><code>∀ n, 0 &lt; n →\n  n &lt; n + 1</code></pre>',
                      page)
        sealed = self.corpus().result('better_bound').sealed.commit
        self.assertIn(f'/blob/{sealed}/results/better_bound/claim.md', page)
        self.assertNotIn('<em>pi', page)

    def test_literature(self):
        shown = _text(self._files()[_RESULT])
        self.assertIn('Bound advanced Gamma (2026) , Theorem 1.1', shown)
        self.assertIn('Not read in full É. Épsilon, An older result', shown)
        self.assertIn('Why The ratio of trees is cited.', shown)

    def test_history(self):
        shown = _text(self._files()[_RESULT])
        for words in ('2026-11-21 10:00 Claim proposed. Researcher on codex.',
                      'Review 1: revise, graded known. Required changes: Cite '
                      'it.', 'Claim revised.',
                      '2026-11-21 11:00 Review 2: approved, graded '
                      'incremental. Required changes: Cite it. Reviewer on '
                      'claude-code, m-1.', '2026-11-23 10:00 Sealed.'):
            self.assertIn(words, shown)
        # The record names the same run as before, so this is not its time.
        self.assertNotIn('Claim revised. Researcher', shown)
        self.assertNotIn('10:00 Claim revised.', shown)

    def test_a_result_without_a_title_a_review_or_a_seal(self):
        page = self._files()['results/new_claim.html']
        shown = _text(page)
        for words in ('new_claim', 'Statement is a draft', 'Not graded yet',
                      'Not verified yet', 'Research Not recorded',
                      'Every link points at the commit that this site was'):
            self.assertIn(words, shown)
        head = self.corpus().head.hash
        self.assertIn(f'/blob/{head}/results/new_claim/claim.md', page)

    def test_a_proof_in_a_shared_file_has_no_length(self):
        files = self.corpus().result('known_bound').files
        proof = [f for f in files if f.label == wording.FILE_PROOF][0]
        self.assertEqual(proof.lines, 0)
        self.assertTrue(proof.path.endswith('/Proofs.lean'))

    def test_statement_source(self):
        content = ('def Stmt_a : Prop := True\n\n'
                   '/-- B. -/\ndef Stmt_b (n : ℕ) : Prop :=\n  x ∧\n    y\n\n'
                   'noncomputable def c := 1\n')
        self.assertEqual(results.statement_source(content, 'Stmt_a'), 'True')
        self.assertEqual(results.statement_source(content, 'Stmt_b'),
                         'x ∧\n  y')
        self.assertEqual(results.statement_source(content, 'Stmt'), '')


class OtherPagesTest(_SiteTestCase):
    """The overview, the model, the questions, the timeline and the feed."""

    def test_overview(self):
        shown = _text(self._files()['index.html'])
        for words in ('4 papers on record',
                      '1 published statement reproduced in Lean',
                      '2 claims proved in Lean and graded by a review 1 '
                      'incremental, 1 known', '2 open questions 3 listed:',
                      '0 of 4 models and results reviewed by a human',
                      'Reproduced 1 of 2 statements', 'questions 3 listed: 2',
                      'Claims 1 incremental, 1 known, 1 not graded yet',
                      'Literature 3 cited by its claims',
                      'Trees: a better bound Incremental'):
            self.assertIn(words, shown)
        # No solution yet: no list of the latest.
        self.assertNotIn(wording.LATEST_SOLVED, shown)

    def test_every_page_says_what_it_is(self):
        head = self.corpus().head.hash
        for path, content in self._files().items():
            if path.endswith('.html'):
                with self.subTest(path=path):
                    self.assertIn(wording.AGENTS_WROTE, content)
                    self.assertIn(f'/commit/{head}', content)

    def test_every_page_shows_a_preview_where_it_is_shared(self):
        for path, content in self._files().items():
            if not path.endswith('.html'):
                continue
            with self.subTest(path=path):
                head = content.split('</head>', 1)[0]
                self.assertLessEqual(len(_description(head)), 200)
                for name in ('og:site_name', 'og:type', 'og:title',
                             'og:description'):
                    self.assertIn(f'<meta property="{name}" content="', head)
                self.assertIn('<meta name="twitter:card" content="summary">',
                              head)

    def test_a_page_describes_itself(self):
        files = self._files()
        self.assertEqual(_description(files[_RESULT]),
                         'The claim better_bound says n*pi/(a*b) < 1.')
        self.assertEqual(_description(files['models/toy.html']),
                         'Alpha-Beta (2005): a toy game')
        self.assertEqual(_description(files['questions.html']),
                         wording.QUESTIONS_LEAD)
        self.assertEqual(_description(files['index.html']),
                         wording.SITE_DESCRIPTION)
        self.assertIn('which of its statements were reproduced in Lean',
                      _description(files[_TREES]))

    def test_a_long_description_is_shortened(self):
        path = 'results/better_bound/result.json'
        record = json.loads((self.root / path).read_text())
        record['claim'] = 'A long claim. ' * 30
        self.commit({path: json.dumps(record)})
        found = _description(self._files()[_RESULT])
        self.assertLessEqual(len(found), 200)
        self.assertTrue(found.startswith('A long claim. A long claim.'))
        self.assertTrue(found.endswith(' …'))

    def test_a_unit_at_level_human(self):
        files = '\n'.join(fixture.SETUP_FILES)
        self.commit({'FROZEN': f'{files}\n'})
        self.lock()
        self.commit({})
        self.assertEqual(self.corpus().human_units, ['toy'])
        page = self._files()['index.html']
        self.assertIn('1 of 4 models and results reviewed by a human',
                      _text(page))

    def test_model(self):
        page = self._files()['models/toy.html']
        shown = _text(page)
        for words in ('Alpha-Beta (2005): a toy game', 'Model review: Agent',
                      'Reproduced in Lean: 1 of 2', 'Stmt_nonempty says',
                      'Claims on this model: 3', 'The sign of a',
                      'Open questions: 2'):
            self.assertIn(words, shown)
        self.assertIn('id="finding-the-sign-of-a"', page)

    def test_questions(self):
        page = self._files()['questions.html']
        shown = _text(page)
        self.assertIn('Open questions: 2', shown)
        self.assertIn('Q1 Tree games Open No solution yet Q2 Star', shown)
        self.assertNotIn('Proposals', shown)
        self.assertNotIn('toy_tree_games`', shown)
        self.assertIn('href="../results/better_bound.html"',
                      self._files()['questions/toy_tree_games.html'])
        self.assertIn('id="toy_tree_games"', page)
        self.assertIn('href="questions/toy_tree_games.html"', page)
        self.assertIn('Alpha-Beta (2005): a toy game 3 listed: 2 open', shown)
        self.assertIn('href="models/toy.html"', page)
        self.assertIn('Left the list 1', shown)
        self.assertIn('Q3 Old games Left the list Superseded', shown)
        model = self._files()['models/toy.html']
        self.assertIn('Q1 Tree games Open No solution yet Q2', _text(model))
        self.assertIn('href="../questions/toy_star_games.html"', model)

    def test_the_page_of_a_question(self):
        page = self._files()['questions/toy_tree_games.html']
        shown = _text(page)
        for words in ('Open questions / toy Tree games Q1 Open No solution yet '
                      'Written by agents', 'Question What is the ratio of '
                      'a tree?', 'Lower bound 13/9 .', 'Number Q1 ( q/1 )',
                      'Id toy_tree_games', 'Listed 2026-11-24',
                      'Model Alpha-Beta (2005): a toy game',
                      'Cite as LoopGT Q1'):
            self.assertIn(words, shown)
        self.assertNotIn('Id `toy_tree_games`', shown)
        self.assertIn('<title>Q1 · Tree games · LoopGT</title>', page)
        # Without the text of its links.
        self.assertIn(
            '<meta name="description" content="What is the ratio of a tree?">',
            page)
        self.assertIn('href="../results/better_bound.html"', page)

    def test_the_page_of_a_question_that_left_the_list(self):
        page = self._files()['questions/toy_old_games.html']
        shown = _text(page)
        self.assertIn('Old games Q3 Left the list Superseded', shown)
        self.assertIn(
            'This question is no longer on the list of open questions. '
            'Replaced by toy_tree_games', shown)
        self.assertIn('href="toy_tree_games.html"', page)
        # Its section was never in frontier.md: no text to keep.
        self.assertNotIn(wording.QUESTION_LAST_TEXT, shown)

    def test_the_short_link_of_a_question(self):
        files = self._files()
        page = files['q/1.html']
        self.assertIn(
            '<meta http-equiv="refresh" content="0; '
            'url=../questions/toy_tree_games.html">', page)
        self.assertIn(
            '<link rel="canonical" href="../questions/toy_tree_games.html">',
            page)
        self.assertIn('Q1 This short link leads to the page of Tree games .',
                      _text(page))
        self.assertEqual(sorted(
            path for path in files if path.startswith('q')), [
                'q/1.html', 'q/1.md', 'q/2.html', 'q/2.md', 'q/3.html',
                'q/3.md', 'questions.html', 'questions/toy_old_games.html',
                'questions/toy_star_games.html', 'questions/toy_tree_games.html'
            ])

    def test_a_question_without_an_id_has_no_page(self):
        about, found = models.parse_questions(
            fixture.FRONTIER.replace('*   **Id.** `toy_tree_games`\n', ''),
            'toy', fixture.REGISTER)
        self.assertEqual(
            about, 'A toy game. [The source](https://example.org/source)')
        self.assertEqual([(q.anchor, q.label) for q in found],
                         [('toy-tree-games', ''), ('toy_star_games', 'Q2')])

    def test_a_question_keeps_its_anchor_when_the_survey_moves_it(self):
        star = fixture.FRONTIER.index('## Star games')
        proposals = fixture.FRONTIER.index('## Proposals')
        tree = fixture.FRONTIER.index('## Tree games')
        moved = (fixture.FRONTIER[:tree] + fixture.FRONTIER[star:proposals] +
                 fixture.FRONTIER[tree:star] + fixture.FRONTIER[proposals:])
        self.commit({'domains/toy/frontier.md': moved})
        found = {
            (q.number, q.anchor) for q in self.corpus().model('toy').questions
        }
        self.assertEqual(found, {(2, 'toy_star_games'), (1, 'toy_tree_games')})
        shown = _text(self._files()['questions.html'])
        self.assertLess(shown.index('Q2 Star games'),
                        shown.index('Q1 Tree games'))

    def test_every_page_has_the_search_panel(self):
        for path, content in self._files().items():
            if not path.endswith('.html'):
                continue
            with self.subTest(path=path):
                directory = posixpath.dirname(path)
                box = re.search(r'<input [^>]*role="combobox"[^>]*>', content)
                self.assertIsNotNone(box)
                self.assertIn('aria-controls="search-panel"', box[0])
                self.assertIn('aria-expanded="false"', box[0])
                panel = re.search(r'<div id="search-panel"[^>]*>', content)[0]
                self.assertIn('role="listbox"', panel)
                self.assertIn(' hidden ', panel)
                for name, target in (('index', 'search.json'), ('root', '')):
                    found = re.search(f'data-{name}="([^"]*)"', panel)[1]
                    if path == layout.NOT_FOUND:
                        # Its addresses are full (layout.Page.absolute).
                        self.assertEqual(found, wording.pages_url() + target)
                        continue
                    self.assertEqual(
                        posixpath.normpath(
                            posixpath.join(directory, found + 'x')),
                        posixpath.normpath(target + 'x'))

    def test_timeline(self):
        shown = _text(self._files()['timeline.html'])
        for words in (
                'Result sealed on Alpha and Beta (2005) : Trees: a better '
                'bound , graded incremental after 2 review rounds. Bound '
                'advanced: Gamma (2026) , lower bound 13/9',
                'Review 1 of Trees: a better bound : revise',
                'Open questions on toy surveyed: 2 listed.',
                '3 findings about Alpha and Beta (2005) recorded.',
                'Alpha and Beta (2005) reproduced: 1 of 2 statements.',
                'Model sealed: toy .'):
            self.assertIn(words, shown)

    def test_feed(self):
        feed = xml.etree.ElementTree.fromstring(
            self._files()['feed.xml'].encode())
        names = {'a': 'http://www.w3.org/2005/Atom'}
        entries = feed.findall('a:entry', names)
        self.assertEqual(len(entries), len(self.corpus().events))
        ids = [entry.find('a:id', names).text for entry in entries]
        self.assertEqual(len(set(ids)), len(ids))
        self.assertTrue(
            feed.find('a:link',
                      names).get('href').startswith(wording.pages_url()))

    def test_method(self):
        page = self._files()['method.html']
        self.assertIn('<h1>Method</h1>', page)
        self.assertIn('/docs/trust_levels.md', page)

    def test_a_survey_that_changes_is_an_event(self):
        shorter = fixture.FRONTIER.replace('## Star games', '## Proposals', 1)
        self.commit({'domains/toy/frontier.md': shorter})
        numbers = [
            e.number for e in self.corpus().events if e.kind == history.SURVEYED
        ]
        self.assertEqual(sorted(numbers), [1, 2])

    def _commit_at(self, files: dict[str, str], when: str) -> str:
        """Commits with a fixed author date, whatever the clock says."""
        self.write(files)
        self.git('add', '-A')
        self.git('commit', '-q', '--allow-empty', '-m', 'c', '--date', when)
        return self.git('rev-parse', 'HEAD')

    def test_progress_is_an_event_when_it_changes(self):
        path = 'domains/toy/calibration.md'
        more = fixture.CALIBRATION + '\n## `secondBound` (calibration)\n\nX.\n'
        # All in one second, so only the history can order them.
        when = '2026-11-21T12:00:00+00:00'
        commits = [
            self._commit_at({path: content}, when)
            for content in (more, more + '\nMore.\n', fixture.CALIBRATION, more)
        ]
        found = [(commits.index(e.commit), e.number, e.total)
                 for e in self.corpus().events
                 if e.kind == history.REPRODUCED and e.commit in commits]
        # The second commit changes no number, so it is no event.
        self.assertEqual(found, [(3, 2, 2), (2, 1, 2), (0, 2, 2)])


class SealsTest(_SiteTestCase):
    """What the site says of seals: stale ones, and their dates."""

    def test_a_stale_result_keeps_its_level_and_says_why(self):
        setup = fixture.SETUP_FILES[1]
        lock = json.loads((self.root / 'sealed.lock').read_text())
        # Sealed on a Setup that changed after its seal.
        lock['units']['toy:better_bound']['imports'] = {setup: '0' * 64}
        self.commit({'sealed.lock': json.dumps(lock)})
        result = self.corpus().result('better_bound')
        why = (f'toy:better_bound: {setup}, which it imports, changed after '
               'its seal')
        self.assertEqual(result.stale, (why,))
        self.assertEqual(result.level, 'draft')
        files = self._files()
        shown = _text(files[_RESULT])
        # No new level: the badge of the level says draft, another says why.
        self.assertIn(wording.STATEMENT_LEVELS['draft'], shown)
        self.assertIn(f'>{wording.STALE}</span>', files[_RESULT])
        self.assertIn(wording.stale([why]), shown)
        self.assertNotIn(f'>{wording.STALE}</span>',
                         files['results/known_bound.html'])

    def test_a_reason_given_twice_is_shown_once(self):
        # The core gives a reason per file that a seal imports, so a unit
        # with two such files gives the same reason twice.
        why = 'toy:better_bound: toy@q, which it imports, is not sealed'
        with mock.patch.object(seal, 'result_stale', return_value=[why, why]):
            result = self.corpus().result('better_bound')
        self.assertEqual(result.stale, (why,))
        with mock.patch.object(seal, 'stale', return_value=[why, 'x', why]):
            self.assertEqual(self.corpus().model('toy').stale, (why, 'x'))

    def test_a_migration_of_the_seals_keeps_their_dates(self):
        before = self.corpus().result('better_bound')
        lock = json.loads((self.root / 'sealed.lock').read_text())
        # The history holds the lock of schema 1 that the one migration of
        # the seals rewrote: it adds imports, and changes no seal's time.
        self.commit({
            'sealed.lock':
                json.dumps({
                    'units': {
                        name: {
                            key: value
                            for key, value in entry.items()
                            if key != 'imports'
                        } for name, entry in lock['units'].items()
                    }
                })
        })
        self.commit({'sealed.lock': json.dumps(lock)})
        after = self.corpus().result('better_bound')
        self.assertEqual(after.sealed, before.sealed)
        self.assertEqual(after.events, before.events)
        self.assertEqual(after.stale, ())
        self.assertIn('Sealed 2026-11-23', _text(self._files()[_RESULT]))

    def test_a_stale_model_says_why(self):
        lock = json.loads((self.root / 'sealed.lock').read_text())
        lock['units']['toy']['imports'] = {'lean/LoopGT/Other.lean': '0' * 64}
        self.commit({'sealed.lock': json.dumps(lock)})
        model = self.corpus().model('toy')
        self.assertEqual(
            model.stale,
            ('lean/LoopGT/Other.lean, which it imports, is gone',
             'lean/LoopGT/Other.lean, which it imports, belongs to no unit'))
        self.assertEqual(model.level, 'agent')
        page = self._files()['models/toy.html']
        self.assertIn(f'>{wording.STALE}</span>', page)
        self.assertIn(wording.stale(model.stale), _text(page))

    def test_an_unreadable_seal_file_is_an_error_of_the_corpus(self):
        self.commit({'sealed.lock': 'not json'})
        with self.assertRaisesRegex(corpus.CorpusError,
                                    'sealed.lock is unreadable'):
            self.corpus()


class HistoryTest(unittest.TestCase):
    """Small parsers of the history."""

    def test_outcome(self):
        for review, expected in ((fixture.review('APPROVE', 'KNOWN'),
                                  ('APPROVE', 'KNOWN')),
                                 (fixture.review('REJECT'), ('REJECT', None)),
                                 ('No end', (None, None)), ('', (None, None))):
            self.assertEqual(history.outcome(review), expected)

    def test_run_backend(self):
        self.assertEqual(history.run_backend(fixture.REVIEW_RUN), 'claude-code')
        for run in (None, '', 'x', '20261121T110000Z-reviewer'):
            self.assertIsNone(history.run_backend(run))

    def test_utc(self):
        self.assertEqual(history.utc('2026-11-22T13:21:19+00:00'),
                         '2026-11-22T13:21:19Z')

    def test_anchors_are_unique(self):
        kinds = models.parse_findings('## K\n\n### A\n\nx\n\n### A\n\ny\n')
        self.assertEqual([f.anchor for f in kinds[0].findings],
                         ['finding-a', 'finding-a-2'])
        self.assertEqual(models.parse_findings('## Empty\n\ntext\n'), ())


class SearchTest(_SiteTestCase):
    """The search index, and the search of the page."""

    def _index(self) -> dict:
        return json.loads(search_index.build(self.page()))

    def _paper(self, title: str) -> dict:
        return next(p for p in self._index()['papers'] if p['title'] == title)

    def _node(self, call: str, *arguments: str) -> object:
        """Calls a function of the page's script with the index; needs node.

        Args:
            call: The call, in which ``index`` is the index and ``argv`` the
                arguments.
            *arguments: The arguments.
        """
        node = shutil.which('node')
        if node is None:
            self.skipTest('node is not installed')
        index = self.root / 'index.json'
        index.write_text(search_index.build(self.page()), encoding='utf-8')
        code = ('const site = require(process.argv[1]);'
                'const index = JSON.parse(require("fs").readFileSync('
                'process.argv[2], "utf8"));'
                'const argv = process.argv.slice(3);'
                f'console.log(JSON.stringify({call}));')
        done = subprocess.run(
            [node, '-e', code,
             str(_SCRIPT),
             str(index), *arguments],
            check=True,
            capture_output=True,
            text=True,
            encoding='utf-8')
        return json.loads(done.stdout)

    def _search(self, query: str) -> dict:
        """Searches as the page does; needs node."""
        return self._node('site.search(index, argv[0])', query)

    def test_the_panel(self):
        found = self._node('site.panelGroups(index, argv[0])', 'tree')
        self.assertEqual(found['total'], 6)
        groups = {group['kind']: group for group in found['groups']}
        self.assertEqual(list(groups), ['papers', 'results', 'questions'])
        self.assertEqual(groups['papers']['count'], 4)
        own = groups['papers']['items'][0]
        self.assertEqual(own['title'], 'The ratio of trees')
        self.assertEqual(own['url'], 'papers/gamma-the-ratio-of-trees.html')
        self.assertIn('Carl Gamma', own['note'])
        through = groups['papers']['items'][1]
        self.assertEqual(through['note'], 'Through Trees: a better bound')
        self.assertEqual(groups['results']['items'][0]['url'], _RESULT)
        self.assertEqual(groups['questions']['items'][0]['note'],
                         'Open question Q1 on toy')
        self.assertEqual(
            self._node('site.panelGroups(index, argv[0])', 'nothing'), {
                'groups': [],
                'total': 0
            })

    def test_the_panel_shows_the_first_items_only(self):
        # Eight papers that match, of which the panel shows five.
        found = self._node(
            'site.panelGroups({...index, papers: Array(8).fill('
            'index.papers.find((p) => p.title === argv[0]))}, argv[0])',
            'The ratio of trees')
        papers = found['groups'][0]
        self.assertEqual(papers['count'], 8)
        self.assertEqual(len(papers['items']), 5)
        self.assertEqual(found['total'], 8)

    def test_the_keys_of_the_panel(self):
        moves = self._node(
            '[[-1, 3, "ArrowDown"], [0, 3, "ArrowDown"], [2, 3, "ArrowDown"],'
            ' [-1, 3, "ArrowUp"], [0, 3, "ArrowUp"], [2, 3, "ArrowUp"],'
            ' [-1, 0, "ArrowDown"]].map((m) => site.step(...m))')
        self.assertEqual(moves, [0, 1, 0, 2, 2, 1, -1])

    def test_own_words(self):
        own = self._paper('An older result')['own']
        self.assertEqual(own['title'], 'an older result')
        self.assertEqual(own['authors'], 'e epsilon')
        self.assertIn('journal of bounds', own['venue'])
        self.assertIn('2010', own['venue'].split())
        trees = self._paper('The ratio of trees')['own']
        self.assertIn('preprint', trees['venue'])
        self.assertIn('carl', trees['authors'])

    def test_links(self):
        links_of = self._paper('An older result')['links']
        self.assertEqual([link['id'] for link in links_of], ['better_bound'])
        self.assertIn('trees a better bound', links_of[0]['words'])
        self.assertIn('the claim better bound says', links_of[0]['words'])
        self.assertEqual(links_of[0]['in'], f'{wording.CONTAINS}: Example 5.4')
        self.assertEqual(links_of[0]['read'], 'Abstract only was read')
        source = self._paper('The toy game')['links']
        self.assertIn(('model', 'toy'),
                      [(link['kind'], link['id']) for link in source])
        self.assertNotIn('bad_claim', [link['id'] for link in source])

    def test_results_and_questions(self):
        index = self._index()
        self.assertEqual({r['id'] for r in index['results']},
                         {'better_bound', 'known_bound', 'new_claim'})
        self.assertEqual(
            [q['text'] for q in index['questions']],
            ['What is the ratio of a tree?', 'What is the ratio of a star?'])

    def test_a_match_in_the_own_record(self):
        for query, field in (('ratio trees', 'title'), ('GAMMA', 'authors'),
                             ('ada alpha', 'authors'), ('a alpha', 'authors'),
                             ('Épsilon', 'authors'), ('epsilon', 'authors'),
                             ('2026', 'venue')):
            with self.subTest(query=query):
                found = self._search(query)
                self.assertEqual(len(found['own']), 1, found['own'])
                self.assertIn(field, found['own'][0]['fields'])

    def test_a_match_through_a_result(self):
        found = self._search('trees better')
        self.assertEqual(found['own'], [])
        titles = {item['paper']['title'] for item in found['linked']}
        self.assertEqual(titles, {
            'The toy game', 'The ratio of trees', 'A question',
            'An older result'
        })
        for item in found['linked']:
            self.assertEqual(item['links'][0]['id'], 'better_bound')
        self.assertEqual([r['id'] for r in found['results']], ['better_bound'])

    def test_a_match_through_a_model(self):
        found = self._search('alpha-beta toy')
        self.assertEqual([item['paper']['title'] for item in found['own']],
                         ['The toy game'])

    def test_no_match(self):
        for query in ('nothing here', '', ' , ', 'rees'):
            found = self._search(query)
            self.assertEqual([found['own'], found['linked'], found['results']],
                             [[], [], []])


class BuildTest(_SiteTestCase):
    """The files of the site."""

    def _write(self, name: str) -> pathlib.Path:
        out = self.root.parent / f'{self.root.name}-{name}'
        self.addCleanup(shutil.rmtree, out, True)
        build.write(self.corpus(), out)
        return out

    def test_two_builds_are_equal(self):
        first, second = self._write('a'), self._write('b')
        names = [p.relative_to(first) for p in sorted(first.rglob('*'))]
        self.assertEqual(
            names, [p.relative_to(second) for p in sorted(second.rglob('*'))])
        for name in names:
            if (first / name).is_file():
                self.assertEqual((first / name).read_bytes(),
                                 (second / name).read_bytes(), name)

    def test_every_link_resolves(self):
        self.assertEqual(links.broken(self._write('a')), [])

    def test_broken_links_are_found(self):
        out = self._write('a')
        (out / 'x.html').write_text(
            '<a href="nowhere.html">a</a><a href="index.html#no">b</a>'
            '<a href="https://example.org">c</a><a href="#content">d</a>'
            '<script src="https://example.org/x.js"></script>'
            '<img src="index.html">')
        self.assertEqual(links.broken(out), [
            'x.html: no page nowhere.html',
            'x.html: no id for index.html#no',
            'x.html: no id for #content',
            'x.html: loads https://example.org/x.js',
        ])

    def test_a_directory_that_holds_something_is_refused(self):
        out = self._write('a')
        with self.assertRaises(build.BuildError):
            build.write(self.corpus(), out)

    def test_changes_that_are_not_committed(self):
        self.assertFalse(self.corpus().is_changed)
        self.write({'results/better_bound/summary.md': 'Other.\n'})
        self.assertTrue(self.corpus().is_changed)
        self.assertIn(wording.CHANGED, self._files()['index.html'])

    def test_a_record_that_cannot_be_read(self):
        for path, content in (('results/better_bound/result.json', '{'),
                              ('results/better_bound/sources.json',
                               '[]'), ('domains/toy/domain.json', '{}')):
            with self.subTest(path=path):
                self.write({path: content})
                with self.assertRaises(corpus.CorpusError):
                    self.corpus()
                self.git('checkout', '-q', '--', '.')

    def test_slugs_stay_when_a_record_is_added_elsewhere(self):
        before = {paper.slug for paper in self.corpus().all_papers}
        older = fixture.source('A newer title of the question',
                               fixture.use('model', 'p'),
                               authors=['D. Delta'],
                               doi='10.1000/q')
        first = fixture.better_bound_sources()
        first[3]['doi'] = '10.1000/q'
        self.commit(
            {'results/better_bound/sources.json': fixture.sources_json(*first)})
        self.commit({
            **fixture.claim('a_claim'),
            'results/a_claim/sources.json':
                fixture.sources_json(older),
        })
        self.assertEqual({paper.slug for paper in self.corpus().all_papers},
                         before)


class CommandTest(_SiteTestCase):
    """The command line."""

    def _main(self, *argv: str) -> tuple[int, str]:
        output = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}):
            with contextlib.redirect_stdout(output):
                code = cli.main(['site', *argv])
        return code, output.getvalue()

    def test_a_build(self):
        out = self.root / 'out'
        code, text = self._main('--out', str(out))
        self.assertEqual(code, 0, text)
        self.assertRegex(text, r'wrote \d+ files')
        self.assertTrue((out / 'index.html').is_file())
        code, text = self._main('--out', str(out))
        self.assertEqual(code, 2)
        self.assertIn('not an empty directory', text)

    def test_pairs_that_were_not_joined_are_reported(self):
        records = fixture.better_bound_sources()
        # Two DOIs are versions of one paper; two arXiv ids may be two papers.
        records.append(
            fixture.source('A question',
                           authors=['D. Delta'],
                           arxiv='2301.00002'))
        records[3]['arxiv'] = '2301.00001'
        self.commit({
            'results/better_bound/sources.json': fixture.sources_json(*records)
        })
        code, text = self._main('--out', str(self.root / 'out'))
        self.assertEqual(code, 0)
        self.assertIn('NOT JOINED', text)
        self.assertIn('delta-a-question-2', text)

    def test_a_history_that_was_cut_off_is_refused(self):
        with mock.patch.object(gitlog.Repository,
                               'is_shallow',
                               return_value=True):
            code, text = self._main('--out', str(self.root / 'out'))
        self.assertEqual(code, 2)
        self.assertIn('cut off', text)
        self.assertFalse((self.root / 'out').exists())

    def test_without_git(self):
        shutil.rmtree(self.root / '.git')
        with mock.patch.dict(os.environ,
                             {'GIT_CEILING_DIRECTORIES': str(self.root)}):
            code, text = self._main('--out', str(self.root / 'out'))
        self.assertEqual(code, 2)
        self.assertIn('error: git', text)


class TableTest(unittest.TestCase):
    """A table on a narrow screen."""

    def test_a_table_of_few_columns_shows_a_block_per_row(self):
        found = str(layout.table(('a', 'b', 'c'), ()))
        self.assertIn('<div class="scroll stack">', found)

    def test_a_wider_table_scrolls(self):
        found = str(layout.table(('a', 'b', 'c', 'd'), ()))
        self.assertIn('<div class="scroll">', found)


class RulesTest(unittest.TestCase):
    """Rules about the generator itself."""

    def test_the_name_and_the_address_stand_in_one_place(self):
        address = wording.REPOSITORY_URL.split('://', 1)[1]
        for path in sorted(_PACKAGE.rglob('*')):
            if path.is_file() and path.suffix in ('.py', '.js', '.css'):
                content = path.read_text(encoding='utf-8')
                expected = int(path.name == 'wording.py')
                with self.subTest(path=path.name):
                    # The address may hold the name too.
                    self.assertEqual(
                        content.replace(address, '').count(wording.SITE_NAME),
                        expected)
                    self.assertEqual(content.count(address), expected)

    def test_nothing_is_loaded_from_another_host(self):
        static = _PACKAGE / 'static'
        for path in sorted(static.iterdir()):
            if path.suffix not in ('.css', '.js', '.svg'):
                continue
            # The namespace of an SVG file names no host it loads from.
            content = path.read_text(encoding='utf-8').replace(
                'xmlns="http://www.w3.org/2000/svg"', '')
            # A style sheet may load a file that stands beside it: the font.
            for target in re.findall(r'url\("([^"]*)"\)', content):
                self.assertTrue((static / target).is_file(), target)
            content = re.sub(r'url\("[\w.-]+"\)', '', content)
            for word in ('http:', 'https:', '//cdn', '@import', 'url(',
                         'innerHTML', 'eval('):
                self.assertNotIn(word, content, path.name)

    def test_every_level_and_grade_has_words(self):
        self.assertEqual(set(wording.LEVELS), set(wording.STATEMENT_LEVELS))
        self.assertEqual(set(wording.TRUST), set(wording.TRUST_SHORT))

    def test_the_section_of_every_page_exists(self):
        self.assertEqual([path for _, path in wording.SECTIONS], [
            layout.OVERVIEW, layout.PAPERS, layout.MODELS, layout.QUESTIONS,
            layout.RESULTS, layout.METHOD
        ])
        self.assertEqual({path for _, path in wording.PAGES}, {
            layout.OVERVIEW, layout.PAPERS, layout.RESULTS, layout.MODELS,
            layout.QUESTIONS, layout.TIMELINE, layout.METHOD
        })


@unittest.skipUnless((_REPO_ROOT / '.git').exists() and shutil.which('git'),
                     'not a git work tree')
class ThisRepositoryTest(unittest.TestCase):
    """The site of this repository."""

    def test_links_resolve_and_builds_are_equal(self):
        with mock.patch.dict(os.environ, git_fixture.environment(), clear=True):
            first = build.files(corpus.load(_REPO_ROOT))
            second = build.files(corpus.load(_REPO_ROOT))
        self.assertEqual(first, second)
        with tempfile.TemporaryDirectory() as name:
            out = pathlib.Path(name)
            build.save(first, out)
            self.assertEqual(links.broken(out), [])


if __name__ == '__main__':
    unittest.main()
