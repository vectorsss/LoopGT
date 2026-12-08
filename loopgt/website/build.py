"""Puts the files of the site together."""

import pathlib

from loopgt.website import agents
from loopgt.website import corpus as corpus_lib
from loopgt.website import feed
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website import model_page
from loopgt.website import pages
from loopgt.website import paper_page
from loopgt.website import question_page
from loopgt.website import result_page
from loopgt.website import search_index
from loopgt.website import wording

_STATIC = pathlib.Path(__file__).resolve().parent / 'static'


class BuildError(ValueError):
    """The site cannot be written."""


def files(corpus: corpus_lib.Corpus) -> dict[str, str | bytes]:
    """Returns the files of the site.

    Args:
        corpus: What the site shows.

    Returns:
        The text of each file, by its path in the site.
    """

    def page(path: str) -> layout.Page:
        return layout.Page(corpus, path)

    found = {
        layout.OVERVIEW:
            pages.overview(page(layout.OVERVIEW)),
        layout.PAPERS:
            pages.paper_list(page(layout.PAPERS)),
        layout.RESULTS:
            pages.result_list(page(layout.RESULTS)),
        layout.MODELS:
            pages.model_list(page(layout.MODELS)),
        layout.QUESTIONS:
            pages.question_list(page(layout.QUESTIONS)),
        layout.TIMELINE:
            pages.timeline(page(layout.TIMELINE)),
        layout.METHOD:
            pages.method(page(layout.METHOD), corpus_lib.METHOD_PATH),
        layout.INDEX:
            search_index.build(page(layout.PAPERS)),
        layout.FEED:
            feed.build(page(layout.TIMELINE)),
        layout.LLMS:
            agents.llms(page(layout.LLMS)),
        layout.CATALOGUE:
            agents.catalogue(page(layout.CATALOGUE)),
    }
    if corpus.join:
        found[layout.JOIN] = corpus.join
        found[layout.JOIN_PAGE] = pages.for_agents(page(layout.JOIN_PAGE),
                                                   corpus_lib.JOIN_PATH)
    for paper in corpus.all_papers:
        path = layout.paper_path(paper)
        found[path] = paper_page.render(page(path), paper)
    for result in corpus.results + corpus.rejected:
        path = layout.result_path(result.result_id)
        found[path] = result_page.render(page(path), result)
    for model in corpus.models:
        path = layout.model_path(model.name)
        found[path] = model_page.render(page(path), model)
        for question in model.questions + model.retired:
            if not question.question_id:
                continue
            path = layout.question_path(question.question_id)
            found[path] = question_page.render(page(path), model, question)
            if question.number:
                path = layout.short_path(question.number)
                found[path] = question_page.short(page(path), model, question)
                path = layout.card_path(question.number)
                found[path] = agents.card(page(path), model, question)
    found[layout.SITEMAP] = sitemap(found)
    found[layout.NOT_FOUND] = pages.not_found(
        layout.Page(corpus, layout.NOT_FOUND, absolute=True))
    for name in (layout.STYLE, layout.SCRIPT, layout.ICON, layout.FONT_LICENSE):
        found[name] = (_STATIC / name).read_text(encoding='utf-8')
    found[layout.FONT] = (_STATIC / layout.FONT).read_bytes()
    return found


def sitemap(found: dict[str, str | bytes]) -> str:
    """Returns the list of the site's pages for search engines: every page
    but the short links, which lead to a page at once.

    GitHub Pages serves the site under the owner's domain, whose
    ``robots.txt`` the site cannot write, so a search engine learns of the
    list where it is submitted.
    """
    urls = [
        wording.pages_url() + ('' if path == layout.OVERVIEW else path)
        for path in sorted(found)
        if path.endswith('.html') and not path.startswith(layout.SHORT_DIR)
    ]
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' +
            ''.join(f'  <url><loc>{markup.escape(url)}</loc></url>\n'
                    for url in urls) + '</urlset>\n')


def write(corpus: corpus_lib.Corpus, out: pathlib.Path) -> int:
    """Writes the site.

    Args:
        corpus: What the site shows.
        out: The directory, which must be empty or not there.

    Returns:
        The number of files.

    Raises:
        BuildError: If the directory holds something. A page of an earlier
            build would stay there.
    """
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise BuildError(f'{out} is not an empty directory')
    found = files(corpus)
    save(found, out)
    return len(found)


def save(found: dict[str, str | bytes], out: pathlib.Path) -> None:
    """Writes files of the site into a directory: text as UTF-8, and the
    rest, the font, as it is."""
    for name, content in sorted(found.items()):
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(
            content if isinstance(content, bytes) else content.encode('utf-8'))


def report(corpus: corpus_lib.Corpus) -> list[str]:
    """Returns what a build says about the pairs of papers it did not join."""
    return [
        f'NOT JOINED ({reason}): "{first.title}" ({first.slug}) and '
        f'"{second.title}" ({second.slug})'
        for first, second, reason in corpus.table.lookalikes
    ]
