"""HTML that is escaped unless it was built here.

``el`` builds an element. A child that is plain text is escaped, and a child
that is ``Html`` is taken as it is, so text from a record cannot become
markup.
"""

from collections.abc import Iterable
import html

# Elements without content.
_VOID = frozenset({'br', 'hr', 'input', 'link', 'meta'})


class Html(str):
    """Text that is HTML already."""


def escape(value: object) -> Html:
    """Returns a value as HTML; ``Html`` stays as it is."""
    if isinstance(value, Html):
        return value
    return Html(html.escape(str(value), quote=True))


def _flatten(children: Iterable[object]) -> Iterable[object]:
    for child in children:
        if child is None:
            continue
        if isinstance(child, (list, tuple)):
            yield from _flatten(child)
        else:
            yield child


def join(*children: object, sep: str = '') -> Html:
    """Returns children after one another, escaped where they are text.

    Args:
        *children: Text, ``Html``, None, which is skipped, or lists of these.
        sep: Text between two children.
    """
    return Html(escape(sep).join(escape(child) for child in _flatten(children)))


def el(tag: str, /, *children: object, **attributes: object) -> Html:
    """Returns an element.

    Args:
        tag: The tag.
        *children: As in ``join``.
        **attributes: The attributes. A trailing underscore is dropped and
            another one is a hyphen, so ``class_`` and ``aria_label`` work.
            None and False leave the attribute out, True gives it no value.
    """
    parts = [tag]
    for key, value in attributes.items():
        if value is None or value is False:
            continue
        attribute = key.rstrip('_').replace('_', '-')
        parts.append(attribute if value is
                     True else f'{attribute}="{escape(value)}"')
    start = f'<{" ".join(parts)}>'
    if tag in _VOID:
        return Html(start)
    return Html(f'{start}{join(*children)}</{tag}>')
