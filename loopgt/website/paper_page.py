"""The page of a paper."""

from collections.abc import Sequence

from loopgt.records import ledger
from loopgt.records import sources
from loopgt.website import bounds_bar
from loopgt.website import graph
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import papers
from loopgt.website import relations
from loopgt.website import results
from loopgt.website import text
from loopgt.website import wording

# The sections of the relations, in their order, with the names of the jumps.
# Each has one label, so that its heading says no more than its rows.
_SECTIONS = (
    ('advanced', wording.BOUND_ADVANCED, wording.JUMP_ADVANCED),
    ('answered', wording.QUESTION_ANSWERED, wording.JUMP_ANSWERED),
    ('answered-in-part', wording.QUESTION_ANSWERED_PART,
     wording.JUMP_ANSWERED_PART),
    ('contains', wording.CONTAINS, wording.JUMP_CONTAINS),
    ('construction', wording.CONSTRUCTION, wording.JUMP_CONSTRUCTIONS),
    ('bounds', wording.BOUND_CITED, wording.JUMP_BOUNDS),
    ('cited', wording.QUESTION_CITED, wording.JUMP_QUESTIONS_CITED),
)


def target_rows(page: layout.Page, model: models.Model,
                targets: Sequence[models.Target]) -> list[markup.Html]:
    """Returns the rows of a table of statements of a model."""
    base = models.path(model.name, ledger.CALIBRATION_NAME)
    rows = []
    for target in targets:
        proof = (layout.badge(wording.PROVED, 'green') if target.is_proved else
                 layout.badge(wording.NOT_PROVED, 'amber'))
        rows.append(
            el('tr', el('td', page.inline(target.text, base)),
               el('td', el('code', target.name)), el('td', proof)))
    return rows


def _reproduced(page: layout.Page, model: models.Model) -> markup.Html:
    return layout.section(
        wording.reproduced(model.proved, len(model.calibration)),
        el('p', wording.REPRODUCED_NOTE, class_='note'),
        layout.table((wording.STATEMENT, wording.LEAN_THEOREM, wording.PROOF),
                     target_rows(page, model, model.calibration)),
        el('p',
           wording.COMPARED_BY,
           layout.badge(wording.LEVELS[model.level],
                        layout.level_colour(model.level)),
           ' ',
           page.link(model.name, layout.model_path(model.name)),
           class_='note'),
        anchor='reproduced')


def _where(relation: relations.Relation) -> str:
    """Returns the place and the value of a relation."""
    return ': '.join(filter(None, (relation.place, relation.value)))


def _uses(found: Sequence[relations.Relation]) -> markup.Html:
    """Returns what a result uses from this paper, as a list."""
    return el('ul',
              *(el('li', f'{relation.label}: {_where(relation)}')
                for relation in found),
              class_='plain')


def result_card(page: layout.Page, result: results.Result,
                paper: papers.Paper) -> markup.Html:
    """Returns a result that starts from a paper.

    Args:
        page: The page.
        result: The result.
        paper: The paper.
    """
    own, reached = [], {}
    for relation in page.corpus.relations_from(result.result_id):
        if relation.paper is paper:
            own.append(relation)
        elif relation.label in relations.REACHING:
            reached.setdefault(relation.label, []).append(relation)
    rows = [(wording.USES, _uses(own))]
    for label in relations.REACHING:
        if label not in reached:
            continue
        name = wording.CONTAINED_IN if label == wording.CONTAINS else label
        rows.append((name,
                     el('ul',
                        *(el('li', page.paper(relation.paper),
                             f': {_where(relation)}')
                          for relation in reached[label]),
                        class_='plain')))
    return el('article',
              page.result_head(result),
              layout.definitions(rows, 'uses'),
              class_='card')


def _result_sections(page: layout.Page,
                     paper: papers.Paper) -> list[tuple[str, str, list]]:
    """Returns the results that start from a paper, by their grade."""
    starting = page.corpus.starting_from(paper)
    new = [
        r for r in starting
        if r.grade in (ledger.SUBSTANTIVE, ledger.INCREMENTAL)
    ]
    known = [r for r in starting if r.grade == ledger.KNOWN]
    rest = [r for r in starting if r.grade not in ledger.GRADES]
    return [('new', wording.NEW_RESULTS, new),
            ('known', wording.KNOWN_RESULTS, known),
            ('ungraded', wording.UNGRADED_RESULTS, rest)]


_NOTES = {
    'new': wording.NEW_RESULTS_NOTE,
    'known': wording.KNOWN_RESULTS_NOTE,
    'ungraded': wording.UNGRADED_RESULTS_NOTE,
}


def _relation_section(page: layout.Page, anchor: str, label: str,
                      found: Sequence[relations.Relation]) -> markup.Html:
    """Returns a section of the relations with one label."""
    if label == wording.CONTAINS:
        return _contained(page, anchor, found)
    rows = []
    for relation in found:
        result = page.corpus.result(relation.result_id)
        rows.append(
            el('tr', el('td', relation.place or ''), el('td', relation.value),
               el('td', page.result(result), ' ', layout.grade_badge(result))))
    return layout.section(f'{label}: {len(found)}',
                          layout.table(
                              (wording.PLACE, wording.VALUE, wording.RESULT),
                              rows),
                          anchor=anchor)


def _contained(page: layout.Page, anchor: str,
               found: Sequence[relations.Relation]) -> markup.Html:
    """Returns the claims that a paper already contains a part of: the
    part, the claim and why it has its grade all the same."""
    rows = []
    for relation in found:
        result = page.corpus.result(relation.result_id)
        rows.append(
            el(
                'tr', el('td', relation.place or ''),
                el('td', relation.value or wording.PART_NOT_SAID),
                el('td', page.result(result), ' ', layout.grade_badge(result)),
                el(
                    'td',
                    page.link(
                        wording.WHY_GRADE,
                        f'{layout.result_path(result.result_id)}#review'))))
    return layout.section(
        f'{wording.CONTAINS_HEADING}: {len(found)}',
        el('p', wording.CONTAINS_NOTE, class_='note'),
        layout.table((wording.PLACE, wording.PAPER_HAS, wording.CLAIM, ''),
                     rows),
        anchor=anchor)


def _findings(page: layout.Page, model: models.Model) -> markup.Html:
    path = layout.model_path(model.name)
    base = models.path(model.name, ledger.FINDINGS_NAME)
    rows = [(join(page.inline(kind.title, base), f', {len(kind.findings)}'),
             el(
                 'ul',
                 *(el(
                     'li',
                     page.link(page.inline(finding.title, base),
                               f'{path}#{finding.anchor}'))
                   for finding in kind.findings)))
            for kind in model.kinds]
    return layout.section(f'{wording.FINDINGS_ABOUT}: {model.findings}',
                          el('p',
                             wording.FINDINGS_NOTE,
                             ' ',
                             layout.badge(wording.NOT_REVIEWED, 'amber'),
                             class_='note'),
                          layout.definitions(rows, 'uses boxed'),
                          anchor='findings')


def _questions(page: layout.Page, model: models.Model) -> markup.Html:
    number = len(model.questions)
    return layout.section(f'{wording.OPEN_QUESTIONS}: {number}',
                          el('p',
                             wording.QUESTIONS_NOTE,
                             ' ',
                             layout.badge(wording.NOT_REVIEWED, 'amber'),
                             class_='note'),
                          el(
                              'p',
                              page.link(bounds_bar.standing(page, [model]),
                                        f'{layout.QUESTIONS}#{model.name}')),
                          anchor='questions')


def _cited_by(page: layout.Page, paper: papers.Paper) -> str:
    """Returns how many models and results cite a paper."""
    return text.listing(
        text.count(number, noun)
        for number, noun in ((len(page.corpus.models_of(paper)), 'model'),
                             (len(_posing(page, paper)), 'open question'),
                             (len(page.corpus.citing(paper)), 'result'))
        if number)


def _posing(page: layout.Page, paper: papers.Paper) -> list[models.Question]:
    """Returns the open questions whose challenges cite a paper, but those
    of the model that the paper is the source of."""
    return [
        question for model, question in page.corpus.questions_citing(paper)
        if page.corpus.source_of(model.name) is not paper
    ]


def _posed(page: layout.Page, paper: papers.Paper) -> markup.Html | None:
    """Returns the open questions that cite a paper, each where it stands."""
    found = _posing(page, paper)
    if not found:
        return None
    rows = [
        el(
            'li',
            page.link(
                join(f'{question.label} · ' if question.label else None,
                     page.inline(question.title)),
                layout.question_path(question.question_id)), ' ',
            bounds_bar.state_badge(question)) for question in found
    ]
    return layout.section(f'{wording.CITED_BY_QUESTIONS}: {len(found)}',
                          el('p',
                             wording.CITED_BY_QUESTIONS_NOTE,
                             class_='note'),
                          el('ul', *rows, class_='links'),
                          anchor='posed')


def _around(page: layout.Page, model: models.Model) -> markup.Html | None:
    """Returns the papers cited around a starting paper, folded: those
    behind its open questions, then those that its claims cite."""
    posed, cited = page.corpus.cited_around(model)
    if not posed and not cited:
        return None
    parts = []
    for heading, note, found in ((wording.PAPERS_POSED,
                                  wording.PAPERS_POSED_NOTE, posed),
                                 (wording.PAPERS_CITED,
                                  wording.PAPERS_CITED_NOTE, cited)):
        if not found:
            continue
        rows = []
        for paper, citing in found:
            links = [
                page.link(
                    join(f'{unit.label} · ' if unit.label else None,
                         page.inline(unit.title)),
                    layout.question_path(unit.question_id)) if isinstance(
                        unit, models.Question) else page.result(unit)
                for unit in citing
            ]
            rows.append(
                el(
                    'li', page.link(paper.label, layout.paper_path(paper)),
                    ' · ', el('span', paper.title, class_='reftitle'),
                    el('span', ' · ', wording.read(paper.read), class_='unread')
                    if paper.read != sources.FULL else None,
                    el('span', ' — ', join(*links, sep='; '), class_='why')))
        parts += [
            el('h3', f'{heading}: {len(found)}'),
            el('p', note, class_='note'),
            el('ol', *rows, class_='refs')
        ]
    return layout.section(
        f'{wording.AROUND_HEADING}: {len(posed) + len(cited)}',
        el('details',
           el('summary', wording.cited_around(len(posed), len(cited))),
           *parts,
           class_='refs'),
        anchor='around')


def identifiers(paper_text: papers.Text) -> list[markup.Html]:
    """Returns the links of a text: its DOI, its arXiv id and its links."""
    found = []
    if paper_text.doi:
        found.append(
            (f'doi:{paper_text.doi}', f'https://doi.org/{paper_text.doi}'))
    if paper_text.arxiv:
        found.append((f'arXiv:{paper_text.arxiv}',
                      f'https://arxiv.org/abs/{paper_text.arxiv}'))
    known = {address for _, address in found}
    found += [(link.split('://', 1)[-1].split('/', 1)[0], link)
              for link in paper_text.links
              if link not in known]
    return [el('a', name, href=address) for name, address in found]


def _record(page: layout.Page, paper: papers.Paper) -> markup.Html:
    venues = el('ul',
                *(el('li', found.venue or found.title, ' ',
                     page.unread(found.read) if len(paper.texts) > 1 else None)
                  for found in paper.texts),
                class_='plain')
    links = [
        el('li', link) for found in paper.texts for link in identifiers(found)
    ]
    # A challenge's records (``<model>@<question>``) say much about the
    # challenge; they are the notes of a paper only that nothing else cites.
    own = [entry for entry in paper.entries if '@' not in entry.unit]
    notes = dict.fromkeys(entry.record['note']
                          for entry in own or paper.entries
                          if entry.record.get('note'))
    rows = [
        (wording.AUTHORS, ', '.join(paper.names)),
        (wording.VENUE if len(paper.texts) == 1 else wording.VENUES, venues),
        (wording.LINKS,
         el('ul', *dict.fromkeys(links), class_='plain') if links else None),
        (wording.CITED_BY, _cited_by(page, paper)),
        (wording.READ_BY, wording.read(paper.read)),
        (wording.NOTES,
         el('ul', *(el('li', note) for note in notes), class_='plain')
         if notes else None),
    ]
    return layout.section(wording.RECORD,
                          layout.definitions(rows),
                          class_='side')


def _linked(page: layout.Page, paper: papers.Paper) -> markup.Html | None:
    """Returns the papers that the results citing this one reach."""
    found: dict[papers.Paper, None] = {}
    for result in page.corpus.citing(paper):
        for relation in page.corpus.relations_from(result.result_id):
            if (relation.label in relations.REACHING and
                    relation.paper is not paper):
                found.setdefault(relation.paper)
    if not found:
        return None
    return layout.section(wording.LINKED_PAPERS,
                          el('ul',
                             *(el('li', page.paper(other)) for other in found),
                             class_='links'),
                          class_='side')


def _yours() -> markup.Html:
    return layout.section(wording.YOURS,
                          el('p', wording.YOURS_NOTE),
                          el(
                              'p',
                              el('a',
                                 wording.OPEN_ISSUE,
                                 href=f'{wording.REPOSITORY_URL}/issues')),
                          class_='side boxed')


def _head(page: layout.Page, paper: papers.Paper) -> markup.Html:
    tags = [
        layout.badge(join(wording.SOURCE_OF_MODEL, ' ', page.model(model.name)))
        for model in page.corpus.models_of(paper)
    ]
    colour = 'grey' if paper.read == 'full' else 'amber'
    tags.append(layout.badge(wording.read(paper.read), colour))
    byline = ' · '.join(filter(None, (', '.join(paper.names), paper.venue)))
    first = identifiers(paper.texts[0])
    return el('section',
              el('p',
                 page.link(wording.PAPERS, layout.PAPERS),
                 ' / ',
                 paper.label,
                 class_='crumbs'),
              el('h1', paper.title),
              el('p', byline, class_='byline'),
              el('p', join(*first, sep=' '), ' ', join(*tags, sep=' ')),
              class_='head')


def _graph(page: layout.Page, paper: papers.Paper) -> markup.Html | None:
    picture = graph.of_paper(page, paper)
    if picture is None:
        return None
    legend = [
        el('span', el('span', '', class_=f'key {colour}'), ' ', words)
        for colour, words in wording.LEGEND
    ]
    return layout.section(wording.FROM_THIS_PAPER,
                          el('div', picture, class_='canvas', tabindex='0'),
                          el('p', *legend, class_='legend'))


class _Body:
    """The sections of a paper's page and the jumps to them."""

    def __init__(self, page: layout.Page, paper: papers.Paper):
        self._page = page
        self._paper = paper
        self.sections: list[markup.Html] = []
        self.jumps: list[markup.Html] = []
        self._build()

    def _jump(self, number: int, names: str | tuple[str, str],
              anchor: str) -> None:
        name = names if isinstance(names, str) else names[number != 1]
        self.jumps.append(
            el('a', el('b', number), f' {name}', href=f'#{anchor}'))

    def _build(self) -> None:
        page, paper = self._page, self._paper
        sources_of = page.corpus.models_of(paper)
        for model in sources_of:
            if model.calibration:
                self.sections.append(_reproduced(page, model))
                self._jump(model.proved, wording.JUMP_REPRODUCED, 'reproduced')
        carded: dict[str, str] = {}
        names = {
            'new': wording.JUMP_NEW,
            'known': wording.JUMP_KNOWN,
            'ungraded': wording.JUMP_UNGRADED,
        }
        for anchor, title, found in _result_sections(page, paper):
            if not found:
                continue
            carded.update((result.result_id, anchor) for result in found)
            cards = [result_card(page, result, paper) for result in found]
            self.sections.append(
                layout.section(f'{title}: {len(found)}',
                               el('p', _NOTES[anchor], class_='note'),
                               *cards,
                               anchor=anchor))
            self._jump(len(found), names[anchor], anchor)
        self._relations(carded)
        posed = _posed(page, paper)
        if posed is not None:
            self.sections.append(posed)
            self._jump(len(_posing(page, paper)), wording.JUMP_POSED, 'posed')
        for model in sources_of:
            if model.findings:
                self.sections.append(_findings(page, model))
                self._jump(model.findings, wording.JUMP_FINDINGS, 'findings')
            if model.questions or model.retired:
                self.sections.append(_questions(page, model))
                self._jump(len(model.questions), wording.JUMP_QUESTIONS,
                           'questions')
            around = _around(page, model)
            if around is not None:
                self.sections.append(around)
                posed, cited = page.corpus.cited_around(model)
                self._jump(
                    len(posed) + len(cited), wording.JUMP_AROUND, 'around')

    def _relations(self, carded: dict[str, str]) -> None:
        """Adds the relations that the cards do not show already.

        The headline relations are always shown on their own. The cited ones
        of a result that starts from the paper stand on its card only.

        Args:
            carded: The results that have a card, with the section it is in.
        """
        found = self._page.corpus.relations_of(self._paper)
        for anchor, label, names in _SECTIONS:
            own = [r for r in found if r.label == label]
            headline = label in relations.REACHING
            shown = [r for r in own if headline or r.result_id not in carded]
            if shown:
                self.sections.append(
                    _relation_section(self._page, anchor, label, shown))
                self._jump(len(shown), names, anchor)
            elif own and label == wording.CONSTRUCTION:
                self._jump(len({r.result_id for r in own}), names,
                           carded[own[0].result_id])


def render(page: layout.Page, paper: papers.Paper) -> str:
    """Returns the page of a paper."""
    body = _Body(page, paper)
    jumps = (el(
        'nav', *body.jumps, aria_label=wording.ON_THIS_PAGE, class_='pills')
             if body.jumps else None)
    main = el('div', *body.sections, class_='main')
    side = el('aside',
              _record(page, paper),
              _linked(page, paper),
              _yours(),
              class_='aside')
    return page.render(paper.label,
                       _head(page, paper),
                       jumps,
                       _graph(page, paper),
                       el('div', main, side, class_='columns'),
                       description=wording.paper_description(
                           paper.title, paper.names),
                       current=wording.PAPERS)
