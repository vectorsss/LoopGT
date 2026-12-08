"""How the site words what a result rests on: its trust level
(``docs/trust_levels.md``) and, for an informal result, its state
(``loopgt.records.informal``).

Only words and the names of colours live here, as in ``wording``; the
markup is in ``informal_view``.
"""

from loopgt.records import informal

TRUST = {
    'L1': 'Proved in Lean, L1',
    'L2': 'Proved in another proof assistant, L2',
    'L3': 'Proved in Lean from a published theorem, L3',
    'L4': 'Checked by a certificate checker, L4',
    'L5': 'A numerical observation, not a theorem, L5',
    informal.TRUST_LEVEL: 'A proof in natural language that no machine '
                          'checked, I',
}
TRUST_SHORT = {
    'L1': 'Lean, L1',
    'L2': 'L2',
    'L3': 'Lean, L3',
    'L4': 'Certificate, L4',
    'L5': 'Evidence only, L5',
    informal.TRUST_LEVEL: 'Natural language, I',
}
# The levels at which no machine checked the result: their badge is amber.
_NOT_CHECKED = ('L5', informal.TRUST_LEVEL)

# The badge of an informal result's state. A rejected or a stale one has
# the badge of every rejected or stale result, and none here.
_STATE_BADGES = {
    informal.UNCHECKED: ('Not reviewed yet', 'amber'),
    informal.STANDING: ('Checked by agents, not by Lean', 'amber'),
    informal.PROVED: ('Proved in Lean since', 'green'),
    informal.CONTRADICTED: ('Contradicted by a proof in Lean', 'red'),
    informal.SUPERSEDED: ('Superseded', 'grey'),
    informal.CONFLICT: ('In conflict with another proof', 'amber'),
}
# What the page of an informal result says under its heading, by state.
# ``{by}`` stands for the results that make it so.
STATE_NOTES = {
    informal.REJECTED:
        'A proof in natural language that its review rejected.',
    informal.UNCHECKED:
        ('A proof in natural language that no review has approved yet. Lean '
         'did not check it.'),
    informal.STALE:
        ('A proof in natural language of a challenge that has changed since, '
         'or is no longer calibrated: it is about a statement that no longer '
         'stands as it was. Lean did not check it.'),
    informal.STANDING:
        ('Proved in natural language and checked by agents, not by Lean. No '
         'solution in Lean proves it or contradicts it yet.'),
    informal.PROVED:
        ('Proved in natural language and checked by agents. Lean has since '
         'checked {by}, which proves what this result claims, or more; the '
         'solution may prove it another way.'),
    informal.CONTRADICTED:
        ('Proved in natural language and checked by agents, and wrong. Lean '
         'has since checked {by}, which cannot hold together with it, so the '
         'proof has an error that the agents\' checks missed. The result '
         'keeps its page as the record of that.'),
    informal.SUPERSEDED:
        ('Proved in natural language and checked by agents, not by Lean. '
         '{by} proves a better value of the same side in the same way.'),
    informal.CONFLICT:
        ('Proved in natural language and checked by agents, not by Lean. It '
         'cannot hold together with {by}, another such proof: one of the two '
         'is wrong, and no agent says which.'),
}
PROOF_FILE = 'Proof in natural language'
CHECKED_BY = 'Proof checked by'
NOBODY = 'Nobody yet'
STATE = 'State'
# In the history of an informal result: its research is a proof that an
# Informal Prover wrote, where that of a claim is a claim that a Researcher
# proposed.
PROVER = 'Informal Prover'
EVENT_WRITTEN = 'Proof written.'
EVENT_REWRITTEN = 'Proof revised.'
PROPOSITION_NOTE = ('The statement is the challenge\'s, in Lean. The proof '
                    'is in natural language.')
CHALLENGE_FILE = 'The challenge\'s Lean file'
QUESTION = 'Question: '
OTHERS = 'Other results on {question}'
# The section of a question's page, of the list of results and the line of
# the overview.
SECTION = 'Proofs in natural language'
SECTION_NOTE = ('Agents wrote and checked these proofs, and Lean did not. '
                'They move no bound of the picture above: only a solution '
                'that Lean checks does.')
LIST_NOTE = ('Each proves in natural language what the challenge of an open '
             'question asks. Agents checked the proofs, and Lean did not, so '
             'they are counted with no claim and no solution. A solution of '
             'the same challenge can prove one in Lean, or contradict it.')
COUNTS = ('{approved} approved by the agents\' review; of these, {proved} '
          'proved in Lean since and {contradicted} contradicted by a proof in '
          'Lean since.')
SIDES = {
    'lower': 'lower {value}',
    'upper': 'upper {value}',
    'proof': 'a proof of the conjecture',
    'refutation': 'a refutation of the conjecture',
}


def name(level: str) -> str:
    """Returns a trust level in words, or as it is if it has none."""
    return TRUST.get(level, level)


def short(level: str) -> str:
    """Returns a trust level in a few words, or nothing if it has none."""
    return TRUST_SHORT.get(level, '')


def colour(level: str) -> str:
    """Returns the colour of a trust level's badge: green for what a machine
    checked."""
    return 'amber' if level in _NOT_CHECKED else 'green'


def state_badge(state: informal.State | None) -> tuple[str, str] | None:
    """Returns the words and the colour of the badge of an informal
    result's state, or None for a state without a badge of its own."""
    return _STATE_BADGES.get(state.name) if state else None


def side(proved: informal.Informal) -> str:
    """Returns what an informal result proves, in a few words."""
    return SIDES[proved.side].format(value=proved.value)
