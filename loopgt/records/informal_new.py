"""A new informal result: what it may claim, and the files it starts from.

An informal result (``loopgt.records.informal``) is a proof in natural
language that agents check and Lean does not. A new one has to say more
than is known, and nothing that Lean has refuted:

*   its challenge is sealed or frozen, and calibrated;
*   no verified solution of the other side crosses its value, or settles
    its conjecture the other way: Lean checked that solution, and no proof
    in natural language stands against it;
*   its value is strictly better than that of every verified solution of
    its side, and a conjecture that a verified solution has settled takes
    none;
*   its value is strictly better than that of the informal result that
    stands on its side, and a conjecture takes one informal result a side.

``cannot_claim`` gives the reasons that refuse one. Crossing the informal
result that stands on the other side is no reason: one of the two is
wrong, no agent says which, and once the new one is approved both are in
conflict and neither stands. ``conflict`` names that result, for whoever
proposes the new one to say so.

A reduction is no solution of its side here, as in the states: it proves
its bound under a hypothesis. A published bound takes no part either,
since it is the baseline inside the challenge's statement; whether a value
crosses the published bound of the other side is for the run that compares
the statement with its source.

A domain also takes only so many informal results that no person has
read. A person's sign-off, ``human_signoff``, is optional, so nothing else
keeps unread proofs from piling up: ``cap_reached`` says when the results
of a domain that agents approved, that Lean has neither proved nor
contradicted, and that nobody signed off (``unsigned``) are as many as the
cap. Whoever starts provers asks it first.

``files`` gives what a new result starts from: its record and its
``claim.md``, generated, and a ``proof.md`` whose section "Statement"
quotes the proposition, with a comment that says what to write. The ledger
refuses that file as long as the comment is there.
"""

import fractions
import json
import pathlib
from typing import Any
from collections.abc import Sequence

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import informal

# The most informal results of a domain that may wait for a reader.
DEFAULT_CAP = 5


def proposed(root: pathlib.Path, domain: str, question: str, side: str,
             value: fractions.Fraction | None) -> informal.Informal | str:
    """Returns the result that a side and a value of a challenge would be,
    or why the challenge takes none of that side and value: it does not
    load, has no such side, the value is not of the side's type, or it is
    not sealed or frozen and calibrated."""
    try:
        challenge = challenges.load(root, domain, question)
    except challenges.ChallengeError as error:
        return str(error)
    unit = challenge.unit
    sides = informal.directions(challenge)
    if side not in sides:
        return (f'the challenge {unit} has no side "{side}"; it has '
                f'{", ".join(sides)}')
    if side not in challenges.SIDES:
        if value is not None:
            return f'a {side} takes no value'
    elif value is None:
        return f'a bound of the side {side} takes a value'
    else:
        wrong = challenges.type_problem(value, challenge.sides[side].value_type)
        if wrong:
            return wrong
    if seal.level(root, unit) == seal.DRAFT:
        return (f'the challenge {unit} is a draft: an informal result proves '
                'what a sealed or frozen challenge asks')
    reason = seal.uncalibrated(root, unit)
    if reason:
        return f'the challenge {unit} is not calibrated: {reason}'
    return informal.Informal(informal.result_id(question, side, value), domain,
                             question, side, value, {})


def cannot_claim(root: pathlib.Path, results: Sequence[Any], domain: str,
                 question: str, side: str,
                 value: fractions.Fraction | None) -> list[str]:
    """Says why a new informal result may not claim a side and value now.

    Args:
        root: Repository root.
        results: Every record of the ledger (``ledger.Result``).
        domain: The domain.
        question: The question of the challenge.
        side: The side.
        value: The value of a side of a bound; None for a conjecture.

    Returns:
        The reasons that refuse it (module docstring); nothing if it may be
        claimed.
    """
    found = proposed(root, domain, question, side, value)
    if isinstance(found, str):
        return [found]
    state = informal.prospect(root, results, found)
    words = {
        informal.CONTRADICTED:
            'the verified solution {} cannot hold together with it: Lean has '
            'checked that solution',
        informal.PROVED:
            'the verified solution {} already proves it in Lean, or more',
        informal.SUPERSEDED:
            'the informal result {} already stands at that value, or at a '
            'better one',
    }
    return [words[state.name].format(name) for name in state.by
           ] if state.name in words else []


def conflict(root: pathlib.Path, results: Sequence[Any], domain: str,
             question: str, side: str,
             value: fractions.Fraction | None) -> str | None:
    """Returns the informal result of the other side that a new one of a
    side and value could not hold together with: once the new one is
    approved, the two are in conflict, and neither stands. None if there is
    none, or if the new one may not be claimed."""
    found = proposed(root, domain, question, side, value)
    if isinstance(found, str):
        return None
    state = informal.prospect(root, results, found)
    return state.by[0] if state.name == informal.CONFLICT else None


def standing(root: pathlib.Path, results: Sequence[Any], domain: str,
             question: str) -> dict[str, dict[str, str | None]]:
    """Returns the informal result that stands in each direction of a
    challenge, with its ``result`` and its ``value``, None for a
    conjecture: a proof in natural language that agents accepted and that
    no solution proves in Lean yet. At most one stands in a direction
    (``informal.states``); a direction without one is left out."""
    states = informal.states(root, results)
    found = {}
    for result in results:
        state = states.get(result.result_id)
        parsed, _ = informal.parse(result)
        if (parsed is not None and state is not None and
                state.name == informal.STANDING and
            (parsed.domain, parsed.question) == (domain, question)):
            found[parsed.side] = {
                'result': result.result_id,
                'value': None if parsed.value is None else str(parsed.value)
            }
    return found


def unsigned(root: pathlib.Path, results: Sequence[Any],
             domain: str) -> list[str]:
    """Returns the informal results of a domain that wait for a reader:
    those that stand or are in conflict, so that only agents vouch for
    them, and that no person has signed off. By id, sorted."""
    states = informal.states(root, results)
    waiting = []
    for result in results:
        state = states.get(result.result_id)
        if (state is None or result.human_signoff or
                state.name not in (informal.STANDING, informal.CONFLICT)):
            continue
        found, _ = informal.parse(result)
        if found is not None and found.domain == domain:
            waiting.append(result.result_id)
    return sorted(waiting)


def cap_reached(root: pathlib.Path,
                results: Sequence[Any],
                domain: str,
                cap: int | None = DEFAULT_CAP) -> str | None:
    """Says why no new informal result of a domain is started now, or
    returns None.

    Args:
        root: Repository root.
        results: Every record of the ledger (``ledger.Result``).
        domain: The domain.
        cap: The most results of the domain that may wait for a reader
            (``unsigned``); None for no limit.
    """
    if cap is None:
        return None
    waiting = unsigned(root, results, domain)
    if len(waiting) < cap:
        return None
    return (f'{len(waiting)} informal result(s) of {domain} wait for a '
            f'person to read them, and the cap is {cap}: '
            f'{", ".join(waiting)}. Sign one off in its record '
            '("human_signoff"), or raise the cap')


def proof_start(domain: str, question: str, side: str,
                value: fractions.Fraction | None) -> str:
    """Returns the ``proof.md`` that a new informal result starts from: its
    section "Statement" with the Lean proposition quoted, and a comment
    that says what to write. The ledger takes the file only once the
    comment is gone and the lemmas are there (``informal.proof_problems``).
    """
    parts = informal.LEMMA_PARTS
    return (f'## {informal.STATEMENT_HEADING}\n\n'
            f'`{informal.expression(domain, question, side, value)}`\n\n'
            f'{informal.COMMENT} Write this file, then remove this comment.\n\n'
            'Below the proposition, say the same in English, with every '
            'definition unfolded down to the Setup: which instances are '
            'valid, what is summed or maximised, which inequalities are '
            'strict, and what the baseline of the challenge adds. The lemmas '
            'use the words of this section, and the last lemma is this '
            'statement.\n\n'
            'Then the lemmas, each a section of this form, numbered from '
            '1:\n\n'
            '    ## Lemma 1. <name>\n\n'
            f'    {parts[0]} <what it says, precisely enough to '
            'formalise>\n\n'
            f'    {parts[1]} <the earlier lemmas it uses, as '
            f'"Lemma 2, Lemma 5", or "{informal.NO_LEMMA}">\n\n'
            f'    {parts[2]} <its proof>\n-->\n')


def files(root: pathlib.Path, domain: str, question: str, side: str,
          value: fractions.Fraction | None) -> dict[str, str] | None:
    """Returns the files of a new informal result and their texts, by path
    from the root: its record and its ``claim.md``, which stay as they are,
    and last the ``proof.md`` to write (``proof_start``). None if the
    question has no number or its challenge does not load.

    Raises:
        domains.DomainError: If the domain does not load.
    """
    record = informal.record(root, domain, question, side, value)
    claim = informal.claim_text(root, domain, question, side, value)
    if record is None or claim is None:
        return None
    folder = f'{paths.RESULTS_DIR}/{record["id"]}'
    return {
        f'{folder}/result.json':
            json.dumps(record, indent=2) + '\n',
        f'{folder}/{informal.CLAIM_NAME}':
            claim,
        f'{folder}/{informal.PROOF_NAME}':
            proof_start(domain, question, side, value),
    }
