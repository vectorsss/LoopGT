"""The page of a model."""

from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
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
    return el('section',
              el('p',
                 page.link(wording.MODELS, layout.MODELS),
                 ' / ',
                 el('code', model.name),
                 class_='crumbs'),
              el('h1', model.title),
              el('p', layout.model_source(page, model), class_='byline'),
              el('p', join(*tags, sep=' ')),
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
    found = [r for r in page.corpus.results if r.record.domain == model.name]
    if not found:
        return None
    return layout.section(
        f'{wording.MODEL_RESULTS}: {len(found)}',
        el('ul',
           *(el('li', page.result_head(result)) for result in found),
           class_='rows'),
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
    if not model.questions:
        return None
    rows = [
        el(
            'li', f'{question.label} ' if question.label else None,
            page.link(
                page.inline(question.title),
                layout.question_path(question.question_id)
                if question.question_id else
                f'{layout.QUESTIONS}#{question.anchor}'))
        for question in model.questions
    ]
    return layout.section(f'{wording.MODEL_QUESTIONS}: {len(rows)}',
                          el('p', layout.badge(wording.NOT_REVIEWED, 'amber')),
                          el('ul', *rows, class_='links'),
                          anchor='questions')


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
                       runs.section(model.runs, wording.RUNS_OF_MODEL),
                       description=model.title,
                       current=wording.MODELS,
                       narrow=True)
