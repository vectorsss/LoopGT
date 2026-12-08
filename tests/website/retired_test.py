"""Tests for the text that a question keeps when it leaves the list."""

import json
import re
import unittest

from loopgt.website import build
from loopgt.website import gitlog
from loopgt.website import models
from loopgt.website import wording
from tests import website_fixture as fixture


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    page = page.replace('<wbr>', '')
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class LastTextTest(fixture.SiteTestCase):
    """A survey or a seal takes a question's section out of frontier.md; its
    page keeps the text that the history last holds."""

    def test_a_question_that_left_the_list_keeps_its_last_text(self):
        register = json.loads(json.dumps(fixture.REGISTER))
        register['toy_tree_games'].update(status='answered',
                                          answered_by='better_bound')
        tree = fixture.FRONTIER.index('## Tree games')
        star = fixture.FRONTIER.index('## Star games')
        self.commit({
            'domains/toy/frontier.md':
                fixture.FRONTIER[:tree] + fixture.FRONTIER[star:],
            'domains/toy/questions.json':
                json.dumps(register),
        })
        day = gitlog.stamp(int(self.git('log', '-1', '--format=%at')))[:10]
        files = build.files(self.corpus())
        shown = _text(files['questions/toy_tree_games.html'])
        self.assertIn(
            f'{wording.QUESTION_LAST_TEXT} The question as frontier.md stated '
            f'it before it left the list on {day}.', shown)
        self.assertIn('Question What is the ratio of a tree?', shown)
        self.assertIn('Answered by Trees: a better bound', shown)
        card = files['q/1.md']
        self.assertIn(f'## {wording.QUESTION_LAST_TEXT}', card)
        self.assertIn('### Question\n\nWhat is the ratio of a tree?', card)
        listed = {q.question_id: q for q in self.corpus().model('toy').retired}
        self.assertEqual(listed['toy_tree_games'].left[:10], day)
        self.assertEqual(listed['toy_old_games'].parts, {})

    def test_the_last_text_is_the_newest_that_held_the_question(self):
        retired = models.Question('Tree games', 'toy_tree_games', {}, 1,
                                  'toy_tree_games', 'answered')
        old = fixture.FRONTIER.replace('ratio of a tree', 'ratio of a bush')
        tree = fixture.FRONTIER.index('## Tree games')
        star = fixture.FRONTIER.index('## Star games')
        gone = fixture.FRONTIER[:tree] + fixture.FRONTIER[star:]
        versions = [('2026-12-03T00:00:00Z', gone),
                    ('2026-12-02T00:00:00Z', fixture.FRONTIER),
                    ('2026-12-01T00:00:00Z', old)]
        found, = models.last_listed((retired,), versions, 'toy')
        self.assertIn('ratio of a tree', found.parts['Question'])
        self.assertEqual(found.left, '2026-12-03T00:00:00Z')
        unknown, = models.last_listed((retired,), versions[:1], 'toy')
        self.assertEqual((unknown.parts, unknown.left), ({}, ''))


if __name__ == '__main__':
    unittest.main()
