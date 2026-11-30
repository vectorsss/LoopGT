"""The Atom feed of the timeline."""

import uuid

from loopgt.website import history
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import pages
from loopgt.website import wording

# The ids of the entries are derived from this one, so they stay the same when
# the site or the repository is renamed.
_NAMESPACE = uuid.UUID('6b1f5c1e-93a4-4f7a-9a53-5d1c7d0f2a64')


def _id(name: str) -> str:
    return f'urn:uuid:{uuid.uuid5(_NAMESPACE, name)}'


def _link(address: str, kind: str = 'alternate') -> markup.Html:
    # In XML the element is closed, which ``el`` does not do to an HTML link.
    return markup.Html(f'<link rel="{kind}" href="{markup.escape(address)}"/>')


def _entry(page: layout.Page, event: history.Event) -> markup.Html:
    address = wording.pages_url() + pages.event_target(page, event)
    name = f'{event.kind} {event.unit} {event.number} {event.commit}'
    return el('entry', el('id', _id(name)),
              el('title', pages.event_text(page, event)),
              el('updated', event.at), _link(address))


def build(page: layout.Page) -> str:
    """Returns the feed.

    Args:
        page: The page that the feed belongs to, for the corpus.
    """
    corpus = page.corpus
    updated = corpus.events[0].at if corpus.events else corpus.head.when
    base = wording.pages_url()
    feed = el('feed',
              el('id', _id('feed')),
              el('title', wording.SITE_NAME),
              el('subtitle', wording.HEADLINE),
              el('updated', updated),
              el('author', el('name', wording.SITE_NAME)),
              _link(base + layout.TIMELINE),
              _link(base + layout.FEED, 'self'),
              *(_entry(page, event) for event in corpus.events),
              xmlns='http://www.w3.org/2005/Atom')
    return f'<?xml version="1.0" encoding="utf-8"?>\n{feed}\n'
