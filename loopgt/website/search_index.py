"""The search index, one JSON file that ``static/site.js`` searches.

A paper is found by its own record: its authors, by the names in ``authors``
or by their ``full_names``, its title, venue and year. It is also found through
what is linked to it: the title and the claim of a result that cites it, and
the name of a model that it is the source of. The page shows the two groups
apart and names what the second was found through, so each paper has its
``own`` words and a list of ``links`` with theirs. All words are folded
(``text.fold``), as the page folds a query.
"""

import json
from typing import Any

from loopgt.records import frontier
from loopgt.records import sources
from loopgt.website import layout
from loopgt.website import markdown
from loopgt.website import models
from loopgt.website import pages
from loopgt.website import papers
from loopgt.website import relations
from loopgt.website import results
from loopgt.website import text
from loopgt.website import trust
from loopgt.website import wording


def _unread(read: str | None) -> str:
    return '' if read == sources.FULL else wording.read(read)


def _own(paper: papers.Paper) -> dict[str, str]:
    """Returns the words of a paper's own records, by where they stand."""
    fields: dict[str, list[str]] = {'authors': [], 'title': [], 'venue': []}
    for entry in paper.entries:
        record = entry.record
        fields['authors'] += record.get('authors') or ()
        fields['authors'] += filter(None, record.get('full_names') or ())
        fields['title'].append(record.get('title') or '')
        fields['venue'] += (record.get('venue') or
                            '', str(record.get('year') or ''))
    return {
        name: ' '.join(dict.fromkeys(text.fold(' '.join(words)).split()))
        for name, words in fields.items()
    }


def _links(page: layout.Page, paper: papers.Paper) -> list[dict[str, Any]]:
    """Returns what a paper is linked to, with the words of each."""
    found = []
    for result in page.corpus.citing(paper):
        uses = [
            relations.describe(entry.record)
            for entry in paper.entries_of(result.result_id, True)
        ]
        reads = papers.best_read(
            entry.record for entry in paper.entries_of(result.result_id, True))
        found.append({
            'id': result.result_id,
            'in': '; '.join(dict.fromkeys(filter(None, uses))),
            'kind': 'result',
            'read': _unread(reads),
            'words': text.fold(f'{result.title} {result.record.claim}'),
        })
    for model in page.corpus.models_of(paper):
        found.append({
            'id': model.name,
            'in': '',
            'kind': 'model',
            'read': _unread(paper.read),
            'words': text.fold(f'{model.name} {model.title}'),
        })
    return found


def _paper(page: layout.Page, paper: papers.Paper) -> dict[str, Any]:
    byline = ' · '.join(filter(None, (', '.join(paper.names), paper.venue)))
    number = len(page.corpus.citing(paper))
    return {
        'title': paper.title,
        'by': byline,
        'url': layout.paper_path(paper),
        'read': _unread(paper.read),
        'cited': text.count(number, 'result') if number else '',
        'facts': [list(fact) for fact in pages.facts(page, paper)],
        'own': _own(paper),
        'links': _links(page, paper),
    }


def _result(result: results.Result) -> dict[str, Any]:
    return {
        'id':
            result.result_id,
        'title':
            result.title,
        'url':
            layout.result_path(result.result_id),
        'claim':
            result.record.claim,
        'grade': [
            layout.grade_colour(result.grade),
            wording.grade(result.grade)
        ],
        'trust':
            trust.short(result.record.trust_level),
        'date':
            result.date,
        'words':
            text.fold(
                f'{result.title} {result.record.claim} {result.record.domain}'),
    }


def _question(model: models.Model, question: models.Question) -> dict[str, Any]:
    # The links of a question are the papers that pose it.
    body = markdown.plain(question.parts.get(frontier.QUESTION_PART, ''), False)
    body = body.rstrip(' ,')
    title = wording.question_title(question.label,
                                   markdown.plain(question.title))
    url = (layout.question_path(question.question_id)
           if question.question_id else f'{layout.QUESTIONS}#{question.anchor}')
    return {
        'title':
            title,
        'url':
            url,
        'text':
            body,
        'where':
            wording.question_of(model.name, question.label),
        'words':
            text.fold(f'{title} {body} {model.name} '
                      f'{question.question_id}'),
    }


def build(page: layout.Page) -> str:
    """Returns the index.

    Args:
        page: The page that the index belongs to, for the corpus.

    Returns:
        A JSON object: the fixed words that the results page shows, the
        models and results by id, and what can be found.
    """
    corpus = page.corpus
    names = {
        model.name: [model.name, layout.model_path(model.name)]
        for model in corpus.models
    }
    names.update(
        (r.result_id, [r.title, layout.result_path(r.result_id)])
        for r in corpus.results)
    index = {
        'wording':
            wording.SEARCH_WORDS,
        'names':
            names,
        'papers': [_paper(page, paper) for paper in pages.by_weight(page)],
        'results': [_result(result) for result in corpus.results],
        'questions': [
            _question(model, question)
            for model in corpus.models
            for question in model.questions
        ],
    }
    return json.dumps(index, ensure_ascii=False, sort_keys=True,
                      indent=1) + ('\n')
