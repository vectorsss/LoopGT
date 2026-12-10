"""The page of a model."""

from loopgt.core import paths
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import paper_runs
from loopgt.records import statement
from loopgt.website import bounds_bar
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import pages
from loopgt.website import paper_page
from loopgt.website import runs
from loopgt.website import wording


def _head(page: layout.Page, model: models.Model) -> markup.Html:
    tags = [
        layout.badge(f'{wording.MODEL_REVIEW}: {wording.LEVELS[model.level]}',
                     layout.level_colour(model.level)),
        layout.badge(wording.reproduced(model.proved, len(model.calibration)),
                     'green'),
    ]
    if model.stale:
        tags.insert(1, layout.badge(wording.STALE, 'amber'))
    return el('section',
              el('p',
                 page.link(wording.MODELS, layout.MODELS),
                 ' / ',
                 el('code', model.name),
                 class_='crumbs'),
              el('h1', model.title),
              el('p', layout.model_source(page, model), class_='byline'),
              el('p', join(*tags, sep=' ')),
              el('p', wording.stale(model.stale), class_='note')
              if model.stale else None,
              el('p',
                 wording.RECHECK,
                 ': ',
                 layout.recheck(page, model.recheck),
                 class_='note') if model.recheck else None,
              class_='head')


def _targets(page: layout.Page, model: models.Model) -> markup.Html:
    others = [t for t in model.targets if not t.is_calibration]
    content = [
        el('p', wording.CALIBRATION_NOTE, class_='note'),
        layout.table((wording.STATEMENT, wording.LEAN_THEOREM, wording.PROOF),
                     paper_page.target_rows(page, model, model.calibration)),
    ]
    if others:
        content += [
            el('p', wording.OTHER_TARGETS_NOTE, class_='note'),
            layout.table(
                (wording.STATEMENT, wording.LEAN_THEOREM, wording.PROOF),
                paper_page.target_rows(page, model, others)),
        ]
    return layout.section(wording.CALIBRATION, *content, anchor='reproduced')


def _results(page: layout.Page, model: models.Model) -> markup.Html | None:
    """Returns the claims on the model; its solutions are with its
    questions."""
    found = [
        r for r in page.corpus.results
        if r.record.domain == model.name and r.is_claim
    ]
    if not found:
        return None
    return layout.section(f'{wording.CLAIMS_ON_MODEL}: {len(found)}',
                          pages.claim_rows(page, found),
                          anchor='results')


def _findings(page: layout.Page, model: models.Model) -> markup.Html:
    """Returns the findings, each with its id."""
    base = models.path(model.name, ledger.FINDINGS_NAME)
    content = []
    for kind in model.kinds:
        content.append(el('h3', page.inline(kind.title, base)))
        for finding in kind.findings:
            content.append(
                el('article',
                   el('h4', page.inline(finding.title, base)),
                   page.markdown(finding.body, base, level=3),
                   id=finding.anchor,
                   class_='card'))
    if not content:
        content = [el('p', wording.NO_FINDINGS)]
    return layout.section(f'{wording.FINDINGS_ABOUT}: {model.findings}',
                          el('p', layout.badge(wording.NOT_REVIEWED, 'amber')),
                          *content,
                          anchor='findings')


def _questions(page: layout.Page, model: models.Model) -> markup.Html | None:
    """Returns the questions of the model as the list of questions shows
    them: bounds, solutions and where each stands."""
    found = pages.listed_order(model)
    if not found:
        return None
    return layout.section(
        f'{wording.MODEL_QUESTIONS}: {len(model.questions)}',
        el('p', bounds_bar.standing(page, [model]), ' ',
           layout.badge(wording.NOT_REVIEWED, 'amber')),
        el('ol',
           *(pages.question_row(page, model, question) for question in found),
           class_='qlist'),
        anchor='questions')


def _text(page: layout.Page, label: str, content: str | None,
          base: str) -> markup.Html | None:
    """A text that a record of a paper keeps, folded, or None."""
    if not content:
        return None
    return el('details', el('summary', label), page.markdown(content, base))


def _tokens(record: dict) -> str | None:
    """The tokens of every run of a paper, by counter."""
    totals: dict[str, int] = {}
    for run in record['runs']:
        for name, count in (run['entry'].get('tokens') or {}).items():
            totals[name] = totals.get(name, 0) + count
    if not totals:
        return None
    return ', '.join(
        wording.counter(name, count) for name, count in totals.items())


def _source(page: layout.Page, model: models.Model,
            source: dict) -> markup.Html:
    """What a paper was built from, by its name. A statement that the model
    keeps is linked, if its file has the digest that the record holds."""
    name = el(
        'code',
        source.get('name') or source.get('description') or
        wording.RUN_NOT_RECORDED)
    for question, digest in model.statements:
        if (source.get('name') == statement.file_name(question) and
                source.get('sha256') == digest):
            return el('a',
                      name,
                      href=wording.file_url(
                          page.corpus.head.hash,
                          statement.path(model.name, question)))
    return name


def _paper(page: layout.Page, model: models.Model, record: dict) -> markup.Html:
    """One record of a paper."""
    base = paper_runs.path(model.name, record['branch'])
    source = record['source'] or {}
    merged = sum(1 for stage in record['stages'] if stage['merged'])
    not_merged = [(entry, claim) for entry in record['candidates']
                  if not entry['merged'] for claim in entry['claims']]
    rows = [
        el('li', el('code', claim['claim']), ': ', claim['verdict'] or '-',
           ', ', claim['grade'] or '-', '. ', entry['why'],
           _text(page, wording.PAPER_CLAIM, claim['claim_text'], base),
           _text(page, wording.PAPER_REVIEW, claim['review'], base),
           _text(page, wording.PAPER_LESSON, claim['negative_example'], base))
        for entry, claim in not_merged
    ]
    rows += [
        el('li', wording.PAPER_NO_CLAIM, ': ', el('code', entry['run_id']),
           _text(page, wording.PAPER_NO_CLAIM, entry['no_claim'], base))
        for entry in record['candidates']
        if entry['no_claim']
    ]
    aside = [
        el('li', el('code', entry['unit'] or entry['branch']),
           ': ', entry['why'],
           _text(page, wording.PAPER_REVIEW, entry['review'], base))
        for entry in record['aside']
        if not (entry['unit'] and ':' in entry['unit'])
    ]
    tokens = _tokens(record)
    return el('article',
              el('h3', el('code', record['branch'])),
              el('p',
                 layout.time(record['recorded']),
                 ' · ',
                 wording.PAPER_SOURCE,
                 ': ',
                 _source(page, model, source),
                 ' · ',
                 wording.paper_facts(merged, len(record['stages']),
                                     len(record['runs'])),
                 f' · {tokens}' if tokens else None,
                 class_='small'),
              el('h4', wording.PAPER_NOT_MERGED) if rows else None,
              el('ul', *rows) if rows else None,
              el('h4', wording.PAPER_ASIDE) if aside else None,
              el('ul', *aside) if aside else None,
              el(
                  'p', wording.PAPER_QUESTIONS, ': ',
                  join(*(el('code', question)
                         for question in record['questions_not_sealed']),
                       sep=', ')) if record['questions_not_sealed'] else None,
              class_='paper-run')


def _papers(page: layout.Page, model: models.Model) -> markup.Html | None:
    """The section of the records of the papers built on a model."""
    if not model.papers:
        return None
    return layout.section(
        wording.MODEL_PAPERS,
        el('p', wording.MODEL_PAPERS_NOTE, class_='note'),
        *(_paper(page, model, record) for record in model.papers),
        anchor='papers')


def render(page: layout.Page, model: models.Model) -> str:
    """Returns the page of a model."""
    about = page.markdown(model.about, models.path(
        model.name, frontier.NAME)) if model.about else None
    return page.render(model.title,
                       _head(page, model),
                       about,
                       _targets(page, model),
                       _results(page, model),
                       _findings(page, model),
                       _questions(page, model),
                       _papers(page, model),
                       runs.section(model.runs, wording.RUNS_OF_MODEL,
                                    f'{paths.DOMAINS_DIR}/{model.name}',
                                    model.published, page.corpus.head.hash),
                       description=model.title,
                       current=wording.MODELS,
                       narrow=True)
