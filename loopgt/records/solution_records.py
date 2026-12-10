"""The records of a solution: what ``new-solution`` writes besides the proof.

A solution (``loopgt.core.solutions``) is a result with a claim unit
generated from its challenge. Every file of it but the proof is generated
too, from the challenge, the side, the value and the question's number, so
that the gate can compare each one with what ``files`` writes:

*   the claim unit, ``solutions.files``;
*   ``results/<claim>/result.json``: status ``candidate``, trust level
    ``L1`` with the theorem, or ``L4`` with the certificate for a solution
    that gives one, and two keys of solutions: ``solves``, the challenge,
    side and value, and ``declared``, the agent and the model that its
    contributor declares. Nothing checks those two; the site shows them as
    declared;
*   ``results/<claim>/claim.md`` and ``summary.md``.

A solution has no review and no ``sources.json`` (its challenge cites the
baseline). It may carry what its contributor reports of how it was made,
which ``auto-solve`` writes and nothing checks: the record of its runs and
what they searched without success (``loopgt.records.searched``). Its
evidence is its own: the proof in
``Claims/<Claim>/``, or the certificate in ``results/<claim>/``, of which
``certificate_text`` writes a first version. ``seal-solutions`` seals it
after its merge and sets it ``verified``.
"""

import json
import pathlib
import textwrap

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.records import ledger
from loopgt.records import questions

DECLARED = 'declared'
SOLVES = 'solves'
DECLARED_KEYS = ('agent', 'model')
# The longest declared value.
MAX_DECLARED = 100
# The files of a result that ``files`` writes.
RESULT_FILES = (ledger.RECORD_NAME, 'claim.md', ledger.SUMMARY_NAME)

_SIDE_WORDS = {
    challenges.LOWER: 'a lower bound above the published one',
    challenges.UPPER: 'an upper bound below the published one',
    solutions.PROOF: 'a proof of the conjecture',
    solutions.REFUTATION: 'a refutation of the conjecture',
}


class SolutionRecordsError(ValueError):
    """The records of a solution cannot be written."""


def result_dir(claim: str) -> str:
    """Returns the directory of a solution's records, from the root."""
    return f'{paths.RESULTS_DIR}/{claim}'


def find_domain(root: pathlib.Path, question: str) -> str:
    """Returns the domain whose register has a question.

    Raises:
        SolutionRecordsError: If no register has it.
    """
    for domain, register in questions.all_registers(root).items():
        if question in register:
            return domain
    raise SolutionRecordsError(f'no register has the question "{question}"')


def declared_problems(value: object) -> list[str]:
    """Checks the ``declared`` key of a solution's record."""
    if not isinstance(value, dict) or set(value) != set(DECLARED_KEYS):
        return [
            f'"{DECLARED}" is an object with the keys '
            f'{", ".join(DECLARED_KEYS)}'
        ]
    return [
        f'"{DECLARED}.{key}" is one line of at most {MAX_DECLARED} characters'
        for key in DECLARED_KEYS
        if not isinstance(value[key], str) or '\n' in value[key] or
        len(value[key]) > MAX_DECLARED
    ]


def _label(root: pathlib.Path, solution: solutions.Solution) -> str:
    entry = questions.load(root, solution.domain).get(solution.question)
    if entry is None or not isinstance(entry.get('number'), int):
        raise SolutionRecordsError(f'"{solution.question}" has no number in '
                                   f'{questions.path(solution.domain)}')
    return questions.label(entry['number'])


def _what(solution: solutions.Solution) -> str:
    what = _SIDE_WORDS[solution.side]
    return what if solution.value is None else f'{what}: {solution.value}'


def _title(solution: solutions.Solution, label: str) -> str:
    """The title of a solution's result, at most ``ledger.MAX_TITLE`` long.

    A title that the value would make longer leaves the value out; the
    claim's sentence still gives it.
    """
    if not solution.assuming:
        title = f'{label}: {_what(solution)}'
        short = f'{label}: {_SIDE_WORDS[solution.side]}'
    else:
        side = solution.side if solution.value is None else (
            f'{solution.side} bound {solution.value}')
        title = f'{label}: {side}, assuming {solution.assuming}'
        short = f'{label}: {solution.side}, assuming {solution.assuming}'
    return title if len(title) <= ledger.MAX_TITLE else short


def _condition(solution: solutions.Solution) -> str:
    """How a reduction's sentence ends: its hypothesis; '' otherwise."""
    if not solution.assuming:
        return ''
    return (f', if the conjecture of the challenge {solution.assumed} '
            'holds')


def record(root: pathlib.Path, solution: solutions.Solution,
           declared: dict) -> dict:
    """Returns a solution's ``result.json``, as an object.

    Raises:
        SolutionRecordsError: If the question has no number.
    """
    label = _label(root, solution)
    theorem = None if solution.certificate else (
        f'{solutions.namespace(solution.domain, solution.claim)}.'
        f'{solutions.THEOREM}')
    bound = solution.side in challenges.SIDES
    return {
        'id': solution.claim,
        'title': _title(solution, label),
        'domain': solution.domain,
        'result_class': 'bound' if bound else 'property',
        'claim': f'Solves the challenge {solution.challenge} of {label}: '
                 f'{_what(solution)}{_condition(solution)}.',
        'trust_level': 'L4' if solution.certificate else 'L1',
        'status': 'candidate',
        'lean_theorem': theorem,
        'certificates': [solution.certificate] if solution.certificate else [],
        'review_verdict': None,
        'review_significance': None,
        'human_signoff': None,
        'research_run': None,
        'review_run': None,
        'unverified_sources': [],
        SOLVES: {
            'challenge': solution.challenge,
            'side': solution.side,
            'value': None if solution.value is None else str(solution.value),
            **({
                'assuming': solution.assumed
            } if solution.assuming else {}),
        },
        DECLARED: {
            key: declared.get(key, '') for key in DECLARED_KEYS
        },
    }


def _citation(challenge: challenges.Challenge, side: str) -> str:
    found = challenge.sides.get(side)
    return found.baseline if found else 'none: a conjecture has no baseline'


def texts(root: pathlib.Path, solution: solutions.Solution,
          declared: dict) -> dict[str, str]:
    """Returns every file that ``new-solution`` writes but the proof.

    Args:
        root: Repository root.
        solution: The solution.
        declared: The agent and the model that its contributor declares.

    Returns:
        Each file's path and text: the claim unit, then the result's records.

    Raises:
        SolutionRecordsError: If the question has no number.
        domains.DomainError: If the domain does not load.
        challenges.ChallengeError: If the challenge does not load.
    """
    domain = domains.load(root, solution.domain)
    challenge = challenges.load(root, solution.domain, solution.question)
    label = _label(root, solution)
    found = solutions.files(domain, solution)
    folder = result_dir(solution.claim)
    statement = solutions.statement_file(domain, solution.claim)
    proof = f'{statement[:-len(".lean")]}/{solutions.PROOF_FILE}'
    lean_file = challenges.lean_file(domain, solution.question)
    evidence = (f'*   **Certificate.** `{solution.certificate}`, which the '
                'checker of its type decides: trust level L4.\n'
                if solution.certificate else
                f'*   **Proof.** `{solutions.THEOREM}` in `{proof}`, which the '
                'audit checks.\n')
    checked = ('the checker accepts its certificate'
               if solution.certificate else 'the audit proves it')
    found[f'{folder}/{ledger.RECORD_NAME}'] = json.dumps(
        record(root, solution, declared), indent=2, ensure_ascii=False) + '\n'
    hypothesis, sealed = '', ''
    if solution.assuming:
        hypothesis = (
            '*   **Hypothesis.** The conjecture '
            f'`{challenges.lean_file(domain, solution.assuming)}`, which a '
            f'solution of `{solution.assumed}` would prove.\n')
        sealed = ' and both challenges are sealed'

    found[f'{folder}/claim.md'] = (
        f'# {_title(solution, label)}\n\n'
        f'This result solves the challenge `{solution.challenge}` of the '
        f'question {label}, `{solution.question}`: {_what(solution)}'
        f'{_condition(solution)}.\n\n'
        f'*   **Statement.** `{solutions.STATEMENT}` in `{statement}`.\n'
        f'*   **Challenge.** `{lean_file}` and '
        f'`{challenges.json_file(solution.domain, solution.question)}`.\n'
        f'*   **Baseline.** {_citation(challenge, solution.side)}\n'
        f'{hypothesis}{evidence}\n'
        '`python -m loopgt new-solution` wrote this file, and the gate checks '
        'it against what it writes.\n')
    found[f'{folder}/{ledger.SUMMARY_NAME}'] = (
        f'# {_title(solution, label)}\n\n'
        f'{_what(solution).capitalize()}, for the challenge '
        f'`{solution.challenge}` of the question {label}'
        f'{_condition(solution)}. The statement is the challenge\'s own, '
        'written from a template, so it needs no review: the result is '
        f'verified, at trust level {"L4" if solution.certificate else "L1"}, '
        f'once {checked}{sealed} and `seal-solutions` seals it after the '
        'merge.\n')
    return found


def certificate_text(solution: solutions.Solution,
                     challenge: challenges.Challenge) -> str:
    """Returns the first version of a solution's certificate.

    It names the side's certificate type and holds the solution's value as
    ``data.value``. The contributor adds the instance that the checker
    needs.
    """
    side = challenge.sides[solution.side]
    certificate = {
        'domain': solution.domain,
        'type': side.certificate.certificate_type,
        'claim': f'A valid instance has a value above {solution.value}.',
        'data': {
            'value': str(solution.value)
        },
    }
    return json.dumps(certificate, indent=2, ensure_ascii=False) + '\n'


def proof_text(domain: domains.Domain, solution: solutions.Solution) -> str:
    """Returns the first version of a solution's proof, ``Proof.lean``."""
    found = solutions.namespace(solution.domain, solution.claim)
    module = solutions.statement_module(domain, solution.claim)
    return ('module\n\n'
            f'public import {module}\n\n'
            '/-!\n'
            f'# Solution `{solution.claim}`: proof\n\n' + textwrap.fill(
                f'Prove `{solutions.STATEMENT}` here. Helper lemmas go in '
                'this file or in other files of this folder, in the namespace '
                f'`{found}` (`agents/prompts/solver.md`).',
                width=100,
                break_long_words=False,
                break_on_hyphens=False) + '\n-/\n\n'
            '@[expose] public section\n\n'
            f'namespace {found}\n\n'
            f'theorem {solutions.THEOREM} : {solutions.STATEMENT} := by\n'
            '  sorry\n\n'
            f'end {found}\n')
