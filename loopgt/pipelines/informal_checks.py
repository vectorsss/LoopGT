"""The checks of an informal proof: what each run is asked, and what its
report says.

A draft of an informal result (``loopgt.records.informal``) is a
``proof.md`` that no machine reads. Before it is delivered, agents check
it. The checks run in a fixed order, the cheapest one that can stop a draft
first, and two readings of one proof do not share a model::

    numeric     every inequality on instances, exactly    Explorer
    fidelity    the English statement against the Lean    Setup Reviewer
    draft       the proof alone, adversarially            Reviewer
    lemmas      each lemma alone                          Reviewer, second model
    round       the drafts of a round together            Reviewer
    refutation  the English statement, from nothing       Explorer
    review      the review of record                      Reviewer
    second      the blind review                          Reviewer, second model

Before them comes a check that starts no run: what the draft may claim
(``informal_new.cannot_claim``) and the form of its files, which the ledger
checks.

This module starts no run. It holds what is the same wherever a check
runs, in the solving of a challenge and in the self-test of the checks:

*   ``CHECKS``: for each check its role, its prompt, the report it writes
    in the result's directory, and how much of the result its work tree
    holds (``Check.sees``);
*   ``task``: what its run is asked;
*   ``visible`` and ``material``: the files of the result that its work
    tree holds, so that a run that tests the statement does not see the
    proof, and a reading does not see another reading;
*   ``read`` and ``read_round``: what the closing lines of its report say
    (``Finding``).

A report that does not end as its prompt asks is not read as a failure of
the draft: it is ``UNREAD``, and its run is the one to repeat. A draft goes
on only after a check that ``PASSED``.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import re

from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import claim_review
from loopgt.pipelines import pipeline
from loopgt.records import informal
from loopgt.records import ledger

NUMERIC = 'numeric'
FIDELITY = 'fidelity'
DRAFT = 'draft'
LEMMAS = 'lemmas'
ROUND = 'round'
REFUTATION = 'refutation'
REVIEW = 'review'
SECOND = 'second'

# What the informal prover follows, and the two prompts that read a proof:
# the self-test of the checks is run again when either of these changes.
PROOF_PROMPT = 'agents/prompts/informal_proof.md'
VERIFY_PROMPT = 'agents/prompts/informal_verify.md'
REVIEW_PROMPT = 'agents/prompts/informal_review.md'
_NUMERIC_PROMPT = 'agents/prompts/informal_numeric.md'
_FIDELITY_PROMPT = 'agents/prompts/informal_fidelity.md'

# How much of a result the work tree of a check holds.
STATEMENT = 'statement'  # The record, claim.md, proof.md up to its lemmas.
PROOF = 'proof'  # Also the whole proof, its sources and its certificates.
REPORTS = 'reports'  # Also the evidence and the reports of the checks.

# What a report says of a draft.
PASSED = 'passed'
FAILED = 'failed'
UNREAD = 'unread'

EVIDENCE_NAME = 'evidence.md'
_SOURCES_NAME = 'sources.json'
# The files of a result that are neither its proof nor a report on it: the
# review of record, what it searched, and the pipeline's bookkeeping.
_AFTER_REVIEW = ('review.md', 'review_literature.md', 'review_second.md',
                 'summary.md', 'response.md', 'runs.json')

_SOUND = 'sound'
_GAP = 'gap'
_WRONG = 'wrong'
_READING_WORDS = (_SOUND, _GAP, _WRONG)
_FAILS = 'fails'
_NUMERIC_WORDS = ('tested', 'nothing to test', _FAILS)
_LEMMA_LINE = re.compile(r'LEMMA (\d+): (.+)')
_RESULT_PREFIX = 'RESULT:'


@dataclasses.dataclass(frozen=True)
class Check:
    """One check of a draft.

    Attributes:
        name: Its name.
        role: The role that runs it.
        prompt: The prompt that its task points to.
        report: The file that it writes in the result's directory.
        sees: How much of the result its work tree holds: ``STATEMENT``,
            ``PROOF`` or ``REPORTS``.
        second_model: Whether the second Reviewer's model runs it
            (``second_review``).
        about: The weighted tokens of one run, assumed until runs of the
            kind are on record.
    """
    name: str
    role: str
    prompt: str
    report: str
    sees: str
    second_model: bool = False
    about: int = 500_000

    @property
    def writes(self) -> str:
        """The file that its run writes in the result's directory: its
        report, or ``review.md`` for the blind review, which is written as
        the review of record is and kept under the name of the report."""
        return seal.CLAIM_REVIEW_FILE if self.name == SECOND else self.report


CHECKS = (
    Check(NUMERIC,
          claim_review.REFUTER_ROLE,
          _NUMERIC_PROMPT,
          EVIDENCE_NAME,
          PROOF,
          about=200_000),
    Check(FIDELITY, seal.SETUP_REVIEWER_ROLE, _FIDELITY_PROMPT,
          'review_fidelity.md', STATEMENT),
    Check(DRAFT, claim_review.REVIEWER_ROLE, VERIFY_PROMPT, 'review_draft.md',
          PROOF),
    Check(LEMMAS,
          claim_review.REVIEWER_ROLE,
          VERIFY_PROMPT,
          'review_lemmas.md',
          PROOF,
          second_model=True),
    Check(ROUND, claim_review.REVIEWER_ROLE, VERIFY_PROMPT, 'review_round.md',
          PROOF),
    Check(REFUTATION,
          claim_review.REFUTER_ROLE,
          claim_review.REFUTATION_PROMPT,
          claim_review.REFUTATION_FILE,
          STATEMENT,
          about=200_000),
    Check(REVIEW,
          claim_review.REVIEWER_ROLE,
          REVIEW_PROMPT,
          seal.CLAIM_REVIEW_FILE,
          REPORTS,
          about=1_200_000),
    Check(SECOND,
          claim_review.REVIEWER_ROLE,
          REVIEW_PROMPT,
          ledger.SECOND_REVIEW_NAME,
          REPORTS,
          second_model=True,
          about=1_200_000),
)


@dataclasses.dataclass(frozen=True)
class Finding:
    """What the report of a check says of a draft.

    Attributes:
        check: The check's name.
        outcome: ``PASSED``, ``FAILED``, or ``UNREAD`` for a report that
            does not end as its prompt asks.
        reason: Why it did not pass, in the report's own closing words, or
            what its closing lines lack; for a check that passed, what in
            them the next reader should know, or ''.
        lemmas: The numbers of the lemmas that the report faults.
        wrong: Whether the report says that something is false, with an
            instance, and not only that a step is not shown.
        words: The words of its closing lines, by what stands before the
            colon, such as ``{'VERDICT': 'APPROVE'}``.
    """
    check: str
    outcome: str
    reason: str = ''
    lemmas: tuple[int, ...] = ()
    wrong: bool = False
    words: Mapping[str, str] = dataclasses.field(default_factory=dict)

    @property
    def passed(self) -> bool:
        """Whether the draft goes on to the next check."""
        return self.outcome == PASSED


def by_name(name: str) -> Check:
    """Returns the check of a name.

    Raises:
        KeyError: If there is none.
    """
    return {check.name: check for check in CHECKS}[name]


def report_path(check: Check, result: str) -> str:
    """Returns where a check writes its report on a result, from the root."""
    return f'{paths.RESULTS_DIR}/{result}/{check.report}'


def visible(check: Check, names: Sequence[str]) -> list[str]:
    """Returns the files of a result that the work tree of a check holds.

    A check that tests the statement holds the record, ``claim.md`` and
    ``proof.md``, the last cut down to its part before the lemmas
    (``material``). One that reads the proof also holds its sources and its
    certificates, and neither the evidence nor any report, so that it is a
    reading of its own. The review of record and the blind review hold the
    evidence and the reports too, and never a review of record.

    Args:
        check: The check.
        names: The names of the files in the result's directory.
    """
    first = (ledger.RECORD_NAME, informal.CLAIM_NAME, informal.PROOF_NAME)
    if check.sees == STATEMENT:
        return [name for name in names if name in first]
    reports = {
        other.report for other in CHECKS if other.name not in (REVIEW, SECOND)
    }
    hidden = set(_AFTER_REVIEW) | (set() if check.sees == REPORTS else reports)
    return [
        name for name in names if name not in hidden and
        not name.startswith('runs/') and name != check.report
    ]


def material(check: Check, name: str, text: str) -> str:
    """Returns what the work tree of a check holds of a file of the result:
    the proof up to its lemmas for a check of the statement, and the file
    as it is otherwise."""
    if check.sees == STATEMENT and name == informal.PROOF_NAME:
        return informal.statement_part(text)
    return text


def _opening(check: Check, folders: Sequence[str]) -> str:
    """The first paragraph of a check's task."""
    folder = folders[0]
    proof = f'{folder}/{informal.PROOF_NAME}'
    cut = (f'Your work tree holds {proof} up to its first lemma, and nothing '
           'of the proof.')
    if check.name == NUMERIC:
        return (f'Test the lemmas of the informal result {folder} by '
                f'computation, following {check.prompt}.')
    if check.name == FIDELITY:
        return (f'Compare the section "{informal.STATEMENT_HEADING}" of '
                f'{proof} with the Lean statement of its challenge, following '
                f'{check.prompt}. {cut}')
    if check.name in (DRAFT, LEMMAS):
        return (f'Check the proof of the informal result {folder}, following '
                f'{check.prompt}, with the reading `{check.name}`.')
    if check.name == ROUND:
        return ('Read the proofs of these informal results together, '
                f'following {check.prompt}, with the reading `{check.name}`: '
                f'{", ".join(folders)}.')
    if check.name == REFUTATION:
        return (
            f'Try to refute the informal result {folder}, following '
            f'{check.prompt}. The statement that you test is the section '
            f'"{informal.STATEMENT_HEADING}" of {proof}, as its English says '
            f'it; {informal.CLAIM_NAME} beside it only names the challenge. '
            f'{cut} Your work tree does not hold the challenge\'s files '
            'either: another run compares the English with them, and you '
            'test it as a reader who has not seen them.')
    blind = (' This is a second review, by another model: the first one is '
             'not in your work tree.' if check.name == SECOND else '')
    return (f'Review the informal result {folder}, following {check.prompt}.'
            f'{blind}')


def task(check: Check, result: str, others: Sequence[str] = ()) -> str:
    """Returns the task of a check's run.

    Args:
        check: The check.
        result: The id of the result that it checks.
        others: For the check of a round, the other results of the round.
    """
    folders = [f'{paths.RESULTS_DIR}/{name}' for name in (result, *others)]
    reports = ', '.join(report_path(check, name) for name in (result, *others))
    if check.name == NUMERIC:
        writes = (f'{reports}, and certificates in {folders[0]} if you make '
                  'any')
    elif check.name in (REVIEW, SECOND):
        writes = f'the review files of {folders[0]}'
    else:
        writes = reports
    return '\n\n'.join([
        _opening(check, folders),
        'Nobody is watching this run, so do not ask questions: decide, and '
        f'say in the report what you decided. {pipeline.FOREGROUND}',
        f'Write nothing but {writes}, and keep scripts and scratch files in '
        'your run directory: if anything else in the work tree changes, the '
        'report is not recorded. Commit nothing; the pipeline commits the '
        'report.',
    ])


def _lines(text: str) -> list[str]:
    return [line.strip() for line in text.splitlines() if line.strip()]


def _word(line: str, prefix: str, words: Sequence[str]) -> str | None:
    """The word of a closing line after its prefix, if it is one it takes."""
    if not line.startswith(prefix):
        return None
    found = line[len(prefix):].strip()
    return found if found in words else None


def _unread(check: Check, wanted: str) -> Finding:
    return Finding(
        check.name, UNREAD,
        f'{check.report} does not end with {wanted} ({check.prompt})')


def _graded(lines: Sequence[str], count: int, lemma_words: Sequence[str],
            last: str,
            last_words: Sequence[str]) -> tuple[list[str], str] | None:
    """Reads one line for each lemma, in order, and the line of the draft
    after them, at the end of some lines; None if they do not end so."""
    if len(lines) < count + 1:
        return None
    grades = []
    for number, line in enumerate(lines[-count - 1:-1], start=1):
        found = _LEMMA_LINE.fullmatch(line)
        if (found is None or int(found.group(1)) != number or
                found.group(2) not in lemma_words):
            return None
        grades.append(found.group(2))
    whole = _word(lines[-1], last, last_words)
    return None if whole is None else (grades, whole)


def _numeric(check: Check, lines: Sequence[str], count: int) -> Finding:
    graded = _graded(lines, count, _NUMERIC_WORDS, 'NUMERIC:',
                     ('passes', _FAILS))
    if graded is None:
        return _unread(
            check, f'one line "LEMMA <n>: ..." for each of the {count} lemmas '
            'and the line "NUMERIC: passes" or "NUMERIC: fails"')
    grades, whole = graded
    failing = tuple(number for number, grade in enumerate(grades, start=1)
                    if grade == _FAILS)
    words = {'NUMERIC': whole}
    if whole == 'passes' and not failing:
        return Finding(check.name, PASSED, words=words)
    where = (', '.join(f'Lemma {number}' for number in failing) or
             'the section "Statement" against the calibration')
    return Finding(check.name, FAILED, f'a computation fails: {where}', failing,
                   True, words)


def _reading(check: Check,
             lines: Sequence[str],
             count: int,
             result: str = '') -> Finding:
    graded = _graded(lines, count, _READING_WORDS, 'PROOF:', _READING_WORDS)
    if graded is None:
        of = f' of {result}' if result else ''
        return _unread(
            check, f'one line "LEMMA <n>: sound | gap | wrong" for each of '
            f'the {count} lemmas{of} and the line "PROOF: sound | gap | '
            'wrong"')
    grades, whole = graded
    faulted = tuple(number for number, grade in enumerate(grades, start=1)
                    if grade != _SOUND)
    words = {'PROOF': whole}
    if whole == _SOUND and not faulted:
        return Finding(check.name, PASSED, words=words)
    wrong = whole == _WRONG or _WRONG in grades
    named = ', '.join(
        f'Lemma {number} ({grades[number - 1]})' for number in faulted)
    return Finding(
        check.name, FAILED,
        f'the reading `{check.name}` grades the proof {whole}' +
        (f': {named}' if named else ''), faulted, wrong, words)


def _two_lines(lines: Sequence[str],
               wanted: Sequence[tuple[str, Sequence[str]]]) -> dict | None:
    """Reads the last two lines of a report, each a prefix and one of the
    words it takes; None if they are not so."""
    if len(lines) < 2:
        return None
    found = {}
    for line, (prefix, words) in zip(lines[-2:], wanted):
        word = _word(line, prefix, words)
        if word is None:
            return None
        found[prefix.rstrip(':')] = word
    return found


def _fidelity(check: Check, lines: Sequence[str]) -> Finding:
    words = _two_lines(lines, (('BASELINE:', ('respected', 'crossed')),
                               ('FIDELITY:', ('faithful', 'differs'))))
    if words is None:
        return _unread(
            check, 'the lines "BASELINE: respected | crossed" and '
            '"FIDELITY: faithful | differs"')
    reasons = []
    if words['FIDELITY'] != 'faithful':
        reasons.append('the English of the section "Statement" differs from '
                       'the Lean statement')
    if words['BASELINE'] != 'respected':
        reasons.append('the value crosses the published bound of the other '
                       'side')
    if not reasons:
        return Finding(check.name, PASSED, words=words)
    return Finding(check.name,
                   FAILED,
                   '; '.join(reasons),
                   wrong=words['BASELINE'] != 'respected',
                   words=words)


def _refutation(check: Check, lines: Sequence[str]) -> Finding:
    words = _two_lines(lines, ((claim_review.HYPOTHESES_PREFIX,
                                (claim_review.SATISFIED, claim_review.UNKNOWN)),
                               (claim_review.REFUTATION_PREFIX,
                                (claim_review.FOUND, claim_review.NONE_FOUND))))
    if words is None:
        return _unread(
            check, 'the lines "HYPOTHESES: satisfied | unknown" and '
            '"REFUTATION: none | found"')
    if words['REFUTATION'] == claim_review.FOUND:
        return Finding(check.name,
                       FAILED,
                       'a counterexample to the English statement was found',
                       wrong=True,
                       words=words)
    unknown = words['HYPOTHESES'] == claim_review.UNKNOWN
    return Finding(check.name,
                   PASSED,
                   'no instance that satisfies the hypotheses was given'
                   if unknown else '',
                   words=words)


def _review(check: Check, lines: Sequence[str]) -> Finding:
    words = _two_lines(lines, (('SIGNIFICANCE:', ledger.GRADES),
                               ('VERDICT:', claim_review.VERDICTS)))
    if words is None:
        return _unread(
            check, 'the lines "SIGNIFICANCE: ..." and "VERDICT: ..." of a '
            'review')
    if words['VERDICT'] == seal.APPROVE:
        return Finding(check.name, PASSED, words=words)
    return Finding(check.name,
                   FAILED,
                   f'{check.report} ends with VERDICT: {words["VERDICT"]}',
                   wrong=words['VERDICT'] == claim_review.REJECT,
                   words=words)


def read(check: Check, text: str, lemmas: int) -> Finding:
    """Reads what the report of a check says of a draft.

    Args:
        check: The check; not the one of a round (``read_round``).
        text: The report.
        lemmas: The number of the lemmas of the draft
            (``informal.lemma_count``).

    Raises:
        ValueError: For the check of a round.
    """
    lines = _lines(text)
    if check.name == NUMERIC:
        return _numeric(check, lines, lemmas)
    if check.name in (DRAFT, LEMMAS):
        return _reading(check, lines, lemmas)
    if check.name == FIDELITY:
        return _fidelity(check, lines)
    if check.name == REFUTATION:
        return _refutation(check, lines)
    if check.name in (REVIEW, SECOND):
        return _review(check, lines)
    raise ValueError(f'the report of the check "{check.name}" is about more '
                     'than one draft: read_round reads it')


def read_round(text: str, lemmas: Mapping[str, int]) -> dict[str, Finding]:
    """Reads what the report on the drafts of a round says of each.

    Args:
        text: The report.
        lemmas: The number of the lemmas of each draft of the round, by
            result id.

    Returns:
        The finding for each draft, by result id. If the report does not
        end with a group of lines for each draft, each under a line
        ``RESULT: <id>``, every draft is ``UNREAD``.
    """
    check = by_name(ROUND)
    lines = _lines(text)
    found: dict[str, Finding] = {}
    end = len(lines)
    # The groups stand one after the other at the end, in any order.
    for _ in lemmas:
        start = max((index for index in range(end)
                     if lines[index].startswith(_RESULT_PREFIX)),
                    default=None)
        name = (None if start is None else
                lines[start][len(_RESULT_PREFIX):].strip())
        if name not in lemmas or name in found:
            break
        found[name] = _reading(check, lines[start + 1:end], lemmas[name], name)
        if end - start != lemmas[name] + 2:
            found[name] = _reading(check, [], lemmas[name], name)
        end = start
    if set(found) != set(lemmas):
        missing = _unread(
            check, 'a group of lines for each draft of the round, each under '
            'a line "RESULT: <id>"')
        return {name: missing for name in lemmas}
    return found
