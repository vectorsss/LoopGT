"""The shell that every page has, and the parts that several pages share."""

from collections.abc import Iterable, Sequence
import dataclasses
import posixpath
import re
import textwrap

from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import ledger
from loopgt.records import sources
from loopgt.website import corpus as corpus_lib
from loopgt.website import markdown
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import papers
from loopgt.website import results
from loopgt.website import text
from loopgt.website import trust
from loopgt.website import wording
from loopgt.website import wordmark

STYLE = 'site.css'
SCRIPT = 'site.js'
ICON = 'favicon.svg'
# The font of the pictures of the method, and its license, which goes with
# it wherever it goes.
FONT = 'virgil.woff2'
FONT_LICENSE = 'virgil-license.md'
FEED = 'feed.xml'
INDEX = 'search.json'
# What an agent reads (``agents``).
LLMS = 'llms.txt'
JOIN = 'join.md'
# The page for a person who sends an agent, with the text of ``JOIN``.
JOIN_PAGE = 'join.html'
CATALOGUE = 'index.json'
PAPERS = 'papers.html'
RESULTS = 'results.html'
MODELS = 'models.html'
QUESTIONS = 'questions.html'
TIMELINE = 'timeline.html'
METHOD = 'method.html'
OVERVIEW = 'index.html'
# The page that GitHub Pages serves for an address that has none, and the
# list of the pages for search engines.
NOT_FOUND = '404.html'
# Where the short link and the card of each question are.
SHORT_DIR = 'q/'
SITEMAP = 'sitemap.xml'
# The id of the panel under the search box.
PANEL = 'search-panel'

# Nothing on a page may come from another host.
_POLICY = ('default-src \'none\'; style-src \'self\'; script-src \'self\'; '
           'connect-src \'self\'; img-src \'self\'; font-src \'self\'; '
           'form-action \'self\'; base-uri \'none\'')
# The longest description a page gives to search engines and link previews.
_DESCRIPTION_LENGTH = 200
# A table of at most this many columns shows each row as a block on a
# narrow screen; a wider one scrolls sideways.
_STACKED_COLUMNS = 3
_GRADE_COLOURS = {
    ledger.SUBSTANTIVE: 'blue',
    ledger.INCREMENTAL: 'blue',
}


def paper_path(paper: papers.Paper) -> str:
    """Returns the path of a paper's page in the site."""
    return f'papers/{paper.slug}.html'


def result_path(result_id: str) -> str:
    """Returns the path of a result's page in the site."""
    return f'results/{result_id}.html'


def model_path(name: str) -> str:
    """Returns the path of a model's page in the site."""
    return f'models/{name}.html'


def question_path(question_id: str) -> str:
    """Returns the path of a question's page in the site."""
    return f'questions/{question_id}.html'


def short_path(number: int) -> str:
    """Returns the short path of a question's number, ``q/13.html``."""
    return f'{SHORT_DIR}{number}.html'


def card_path(number: int) -> str:
    """Returns the path of a question's card for agents, ``q/13.md``."""
    return f'{SHORT_DIR}{number}.md'


# A lemniscate on a 24 by 14 grid: two loops that cross at the middle with
# the same tangent, so that the stroke runs through without a corner.
def logo() -> markup.Html:
    """Returns the name of the site as its header shows it: L∞pGT, drawn
    as one picture (``wordmark``). Its link names the site in words
    (``aria_label``)."""
    return wordmark.svg()


def copy_box(title: str,
             lead: str,
             line: str,
             class_: str = 'boxed copybox') -> markup.Html:
    """Returns a line to copy into an agent, under a heading and a lead.

    ``static/site.js`` shows the button that copies it. Without it, a click
    on the line selects all of it (``site.css``).
    """
    return el('section',
              el('h2', title),
              el('p', lead),
              el('div',
                 el('code', line),
                 el('button',
                    wording.COPY,
                    type='button',
                    hidden=True,
                    class_='copy',
                    data_copied=wording.COPIED,
                    data_selected=wording.COPY_SELECTED),
                 class_='copyline'),
              class_=class_)


_BREAKS = re.compile(r'(?<=[._@])|(?<=[a-z0-9])(?=[A-Z])')


def breakable(name: str) -> markup.Html:
    """Returns a long name, such as a Lean theorem or a unit, that may
    break after its dots, underscores and at, and between its words."""
    return join(*_BREAKS.split(name), sep=markup.Html('<wbr>'))


def badge(content: object, colour: str = 'grey') -> markup.Html:
    """Returns a badge in one of the colours of the style sheet."""
    return el('span', content, class_=f'badge {colour}')


def grade_colour(grade: str | None) -> str:
    """Returns the colour of a grade."""
    return _GRADE_COLOURS.get(grade or '', 'grey')


def grade_badge(result: results.Result) -> markup.Html:
    """Returns the badge of a result's grade."""
    if result.is_rejected:
        return badge(wording.REJECTED, 'amber')
    return badge(wording.grade(result.grade), grade_colour(result.grade))


def result_badge(result: results.Result) -> markup.Html | None:
    """Returns the badge of a result in a list: its grade if it has one,
    that it is a solution, or nothing for a claim not graded yet. An
    informal result has the badge of its state instead of a grade's: no
    machine checked it."""
    if result.informal is not None and not result.is_rejected:
        found = trust.state_badge(result.state)
        return badge(*found) if found else None
    if result.is_rejected or result.grade in ledger.GRADES:
        return grade_badge(result)
    if result.solution:
        return badge(wording.SOLUTION_BADGE)
    return None


def level_colour(level: str) -> str:
    """Returns the colour of a review level."""
    return 'green' if level == seal.HUMAN else 'amber'


def time(at: str, minutes: bool = False) -> markup.Html:
    """Returns a time as a date, or as a date with hours and minutes."""
    shown = at[:10] if not minutes else f'{at[:10]} {at[11:16]}'
    return el('time', shown, class_='date', datetime=at)


def section(title: object,
            *children: object,
            anchor: str | None = None,
            level: int = 2,
            class_: str = 'part') -> markup.Html:
    """Returns a section with a heading."""
    return el('section',
              el(f'h{level}', title),
              *children,
              id=anchor,
              class_=class_)


def table(head: Sequence[object], rows: Iterable[markup.Html]) -> markup.Html:
    """Returns a table that fits a narrow screen.

    There a table of at most ``_STACKED_COLUMNS`` columns shows each row as a
    block, and a wider one scrolls sideways.
    """
    stacked = len(head) <= _STACKED_COLUMNS
    return el('div',
              el('table',
                 el('thead', el('tr', *(el('th', cell) for cell in head))),
                 el('tbody', *rows)),
              class_='scroll stack' if stacked else 'scroll')


def recheck(page: 'Page', found: models.Recheck | None) -> markup.Html | None:
    """Returns the outcome of the last recheck of a model or a challenge, how
    many texts it read in full, its day and a link to its file; None if it
    has none."""
    if found is None:
        return None
    said = wording.rechecked(found.verdict, found.finding)
    if found.read:
        said += wording.RECHECK_READ.format(read=text.count(found.read, 'text'))
    return join(
        said, f', {found.on}' if found.on else None, ' · ',
        el('a',
           wording.FILE_RECHECK,
           href=wording.file_url(page.corpus.head.hash, found.file)))


def definitions(rows: Iterable[tuple[object, object]],
                class_: str = 'facts') -> markup.Html:
    """Returns a list of terms; a row without a description is left out."""
    return el('dl',
              *(el('div', el('dt', term), el('dd', description))
                for term, description in rows
                if description not in (None, '', [])),
              class_=class_)


def called(thing: object) -> str:
    """Returns what a paper, a result or a model is called in a sentence."""
    if isinstance(thing, papers.Paper):
        return thing.label
    if isinstance(thing, results.Result):
        return thing.title
    return thing.name if isinstance(thing, models.Model) else str(thing)


@dataclasses.dataclass(frozen=True)
class Page:
    """A page that is being written.

    Attributes:
        corpus: What the site shows.
        path: The path of the page in the site.
        absolute: Whether its links are full addresses: GitHub Pages serves
            ``NOT_FOUND`` at any depth, where a relative link would lead
            astray, and its policy refuses a ``<base>``.
    """
    corpus: corpus_lib.Corpus
    path: str
    absolute: bool = False

    def url(self, target: str) -> str:
        """Returns a path of the site as an address relative to this page."""
        path, hash_, anchor = target.partition('#')
        if path == self.path and hash_:
            return f'#{anchor}'
        if self.absolute:
            return wording.pages_url() + path + hash_ + anchor
        start = posixpath.dirname(self.path) or '.'
        return posixpath.relpath(path, start) + hash_ + anchor

    def link(self, content: object, target: str,
             **attributes: object) -> markup.Html:
        """Returns a link to a path of the site."""
        return el('a', content, href=self.url(target), **attributes)

    def paper(self, paper: papers.Paper, label: str = '') -> markup.Html:
        """Returns a link to a paper, with how far it was read.

        Args:
            paper: The paper.
            label: The text of the link; by default the paper's label.
        """
        return join(
            self.link(label or paper.label,
                      paper_path(paper),
                      title=None if label else paper.title),
            self.unread(paper.read, ' '))

    def unread(self, read: str | None, before: str = '') -> markup.Html:
        """Returns the badge of a text that was not read in full, or ''."""
        if read == sources.FULL:
            return markup.Html('')
        return join(before, badge(wording.read(read), 'amber'))

    def result(self, result: results.Result) -> markup.Html:
        """Returns a link to a result. An informal result has a mark
        beside its link wherever it is named: no machine checked it."""
        link = self.link(result.title, result_path(result.result_id))
        if result.informal is None:
            return link
        return join(link, ' ',
                    badge(trust.short(result.record.trust_level), 'amber'))

    def model(self, name: str) -> markup.Html:
        """Returns a link to a model."""
        return self.link(name, model_path(name))

    def refer(self, parts: Sequence[object]) -> markup.Html:
        """Returns text with links to the things it names."""
        found = []
        for part in parts:
            if isinstance(part, papers.Paper):
                part = self.paper(part)
            elif isinstance(part, results.Result):
                part = self.result(part)
            elif isinstance(part, models.Model):
                part = self.model(part.name)
            found.append(part)
        return join(*found)

    def result_head(self, result: results.Result) -> markup.Html:
        """Returns a result with its grade and its date, in one row."""
        return el('div',
                  self.link(result.title,
                            result_path(result.result_id),
                            class_='title'),
                  el('span',
                     result_badge(result),
                     ' ',
                     time(result.date),
                     class_='aside'),
                  class_='row')

    def resolver(self, base: str) -> markdown.Resolver:
        """Returns where the links of a document lead.

        Args:
            base: The path of the document in the repository.

        Returns:
            A function that leaves web addresses as they are, leads to the
            page of a result for its record and its summary, and to the
            repository for every other file.
        """
        directory = posixpath.dirname(base)

        def resolve(address: str) -> str | None:
            if markdown.web_only(address):
                return address
            path, _, anchor = address.partition('#')
            if not path or ':' in path:
                return None
            target = posixpath.normpath(posixpath.join(directory, path))
            if target.startswith('..'):
                return None
            parts = target.split('/')
            if (parts[0] == paths.RESULTS_DIR and len(parts) == 3 and
                    parts[2] in (ledger.RECORD_NAME, ledger.SUMMARY_NAME) and
                    self.corpus.result(parts[1])):
                return self.url(result_path(parts[1]))
            found = wording.file_url(self.corpus.head.hash, target)
            return f'{found}#{anchor}' if anchor else found

        return resolve

    def markdown(self, content: str, base: str, **options) -> markup.Html:
        """Renders a document of the repository.

        Args:
            content: Its text.
            base: Its path in the repository.
            **options: As for ``markdown.render``.
        """
        return el('div',
                  markdown.render(content, self.resolver(base), **options),
                  class_='document')

    def inline(self, content: str, base: str = '') -> markup.Html:
        """Renders text of a document without blocks."""
        return markdown.inline(content, self.resolver(base))

    def _search(self) -> markup.Html:
        """Returns the search box, with the panel of what it finds.

        ``static/site.js`` fills the panel as the reader types. Without it,
        the box leads to the list of papers, which then searches.
        """
        box = el('input',
                 type='search',
                 name='q',
                 role='combobox',
                 aria_label=wording.SEARCH_LABEL,
                 aria_autocomplete='list',
                 aria_expanded='false',
                 aria_controls=PANEL,
                 placeholder=wording.SEARCH_HINT,
                 autocomplete='off')
        panel = el('div',
                   '',
                   id=PANEL,
                   role='listbox',
                   aria_label=wording.PANEL_LABEL,
                   hidden=True,
                   class_='panel',
                   data_index=self.url(INDEX),
                   data_root=self.url(OVERVIEW)[:-len(OVERVIEW)] or './',
                   data_searching=wording.SEARCHING,
                   data_failed=wording.SEARCH_FAILED)
        # A magnifier, drawn; the words of the button are for screen readers.
        glass = el('svg',
                   el('circle', cx=7, cy=7, r=5.25),
                   el('path', d='M11 11l3.5 3.5'),
                   viewBox='0 0 16 16',
                   width=16,
                   height=16,
                   aria_hidden='true',
                   focusable='false',
                   class_='glass')
        slash = el('kbd',
                   '/',
                   hidden=True,
                   title=wording.SEARCH_KEY,
                   class_='slash')
        return el('form',
                  el('div', glass, box, slash, panel, class_='box'),
                  el('button', wording.SEARCH, type='submit', class_='unseen'),
                  role='search',
                  action=self.url(PAPERS),
                  method='get',
                  class_='search')

    def _header(self, current: str | None) -> markup.Html:
        search = self._search()
        links = [
            self.link(name,
                      target,
                      aria_current='page' if name == current else None)
            for name, target in wording.SECTIONS
        ]
        agents = None
        if self.corpus.join:
            agents = self.link(
                wording.FOR_AGENTS,
                JOIN_PAGE,
                aria_current='page' if current == wording.FOR_AGENTS else None)
        return el(
            'header',
            el('div',
               self.link(logo(),
                         OVERVIEW,
                         class_='name',
                         aria_label=wording.SITE_NAME),
               search,
               agents,
               el('a', wording.REPOSITORY, href=wording.REPOSITORY_URL),
               self._menu(current),
               el('button',
                  wording.THEMES['system'],
                  type='button',
                  title=wording.THEME_TITLE,
                  hidden=True,
                  class_='theme',
                  **{
                      f'data_{name}': label
                      for name, label in wording.THEMES.items()
                  }),
               class_='bar wide'),
            el('nav',
               *links,
               aria_label=wording.SECTIONS_LABEL,
               class_='sections wide'))

    def _menu(self, current: str | None) -> markup.Html:
        """Returns the menu of a narrow screen: the sections, then the
        timeline, the page for agents and the repository, which a wide
        screen shows in the header and the footer. It needs no script."""

        def item(name: str, target: str) -> markup.Html:
            return self.link(name,
                             target,
                             aria_current='page' if name == current else None)

        more = [item(wording.TIMELINE, TIMELINE)]
        if self.corpus.join:
            more.append(item(wording.FOR_AGENTS, JOIN_PAGE))
        more.append(el('a', wording.REPOSITORY, href=wording.REPOSITORY_URL))
        return el('details',
                  el('summary', wording.MENU),
                  el('nav',
                     *(item(name, target) for name, target in wording.SECTIONS),
                     el('div', *more, class_='menu-more'),
                     aria_label=wording.MENU,
                     class_='menu-list'),
                  class_='menu')

    def _footer(self) -> markup.Html:
        head = self.corpus.head
        commit = el('a',
                    head.hash[:7],
                    href=f'{wording.REPOSITORY_URL}/commit/{head.hash}',
                    class_='mono')
        built = join(wording.GENERATED, commit,
                     wording.GENERATED_ON.format(date=head.when[:10]))
        if self.corpus.is_changed:
            built = join(built, ' ', wording.CHANGED)
        return el(
            'footer',
            el('div',
               el('p', wording.AGENTS_WROTE,
                  self.link(wording.THE_METHOD, METHOD), '.'),
               el('p', built),
               el('p', self.link(wording.TIMELINE, TIMELINE), ' · ',
                  self.link(wording.FEED, FEED), ' · ', wording.LICENCE),
               class_='wide'))

    def render(self,
               title: str,
               *content: object,
               description: str | None = None,
               current: str | None = None,
               narrow: bool = False,
               moved_to: str | None = None,
               indexed: bool = True) -> str:
        """Returns the page.

        Args:
            title: Its title.
            *content: What stands between the header and the footer.
            description: What it is about, in a sentence or two, for search
                engines and link previews; else the site's own description.
            current: The section of the navigation that it is.
            narrow: Whether its text is set narrow.
            moved_to: The path of the page that this one leads to at once,
                for a short link.
            indexed: Whether search engines may list it.
        """
        root = (wording.pages_url().rstrip('/') if self.absolute else
                posixpath.relpath('.',
                                  posixpath.dirname(self.path) or '.'))
        about = textwrap.shorten(description or wording.SITE_DESCRIPTION,
                                 _DESCRIPTION_LENGTH,
                                 placeholder=' …')
        head = el(
            'head',
            el('meta', charset='utf-8'),
            el('meta',
               name='viewport',
               content='width=device-width, initial-scale=1'),
            el('meta', http_equiv='Content-Security-Policy', content=_POLICY),
            el('meta',
               http_equiv='refresh',
               content=f'0; url={self.url(moved_to)}') if moved_to else None,
            el('link', rel='canonical', href=self.url(moved_to))
            if moved_to else None,
            None if indexed else el('meta', name='robots', content='noindex'),
            el('title', f'{title} · {wording.SITE_NAME}'),
            el('meta', name='description', content=about),
            # What a link to the page shows where it is shared.
            el('meta', property='og:site_name', content=wording.SITE_NAME),
            el('meta', property='og:type', content='website'),
            el('meta', property='og:title', content=title),
            el('meta', property='og:description', content=about),
            el('meta', name='twitter:card', content='summary'),
            el('link', rel='stylesheet', href=self.url(STYLE)),
            el('link', rel='icon', type='image/svg+xml', href=self.url(ICON)),
            el('link',
               rel='alternate',
               type='application/atom+xml',
               title=wording.SITE_NAME,
               href=self.url(FEED)),
            # Without defer: it applies a chosen theme before anything is
            # shown, and waits for the document for everything else.
            el('script', '', src=self.url(SCRIPT)))
        body = el('body',
                  el('a', wording.SKIP, href='#content', class_='skip'),
                  self._header(current),
                  el('main',
                     *content,
                     id='content',
                     class_='narrow' if narrow else 'wide'),
                  self._footer(),
                  data_root=root)
        return f'<!doctype html>\n{el("html", head, body, lang="en")}\n'


def model_source(page: Page, model: models.Model) -> markup.Html:
    """Returns the source of a model, or that there is none."""
    source = page.corpus.source_of(model.name)
    if source is None:
        return markup.escape(wording.MODEL_NO_SOURCE)
    return join(page.paper(source, source.title), el('br'),
                ', '.join(source.names), ' · ', source.venue or '')
