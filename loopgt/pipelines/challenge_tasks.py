"""What ``auto-challenge`` asks of its agents (``challenge``).

The question as the agents read it (``describe_question``), the tasks of the
Modeler, the Prover and the Setup Reviewer, and the objections that go back
to the Modeler.
"""

import dataclasses
import pathlib

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.pipelines import pipeline
from loopgt.records import frontier
from loopgt.records import lean_certificates
from loopgt.records import questions
from loopgt.records import sources

# What the Prover writes in its run's directory about the targets it did
# not prove.
PROVER_REPORT_NAME = 'calibration_report.md'


@dataclasses.dataclass(frozen=True)
class Subject:
    """What every task names.

    Attributes:
        root: Repository root.
        unit: The challenge.
        question: The question, as the agents read it.
        assumed: Whether the challenge is the hypothesis of a reduction.
        kind: The kind of a new challenge.
    """
    root: pathlib.Path
    unit: seal.Unit
    question: str
    assumed: bool = False
    kind: str = challenges.BOUND

    @property
    def review_file(self) -> str:
        """Where the Setup Reviewer writes its review, from the root."""
        return seal.review_file(self.unit)


def assumed_by(root: pathlib.Path, domain: str, question: str) -> list[str]:
    """Returns the reductions of a domain that assume a question's challenge.

    Args:
        root: Repository root.
        domain: The domain.
        question: The question's id.
    """
    found = []
    pack = root / paths.DOMAINS_DIR / domain
    for claim in domains.claim_ids(pack):
        try:
            solution = solutions.load(root, domain, claim)
        except solutions.SolutionError:
            continue
        if solution is not None and solution.assuming == question:
            found.append(claim)
    return found


def _describe_hypothesis(root: pathlib.Path, domain: str, question: str,
                         claims: list[str]) -> str:
    """Returns the hypothesis of reductions as the agents read it."""
    lean_file = challenges.lean_file(domains.load(root, domain), question)
    return (f'Conjecture `{question}`, which no register has yet. The '
            f'reductions {", ".join(claims)} assume it; its statement is '
            f'`stmt` in `{lean_file}`, as it was submitted with them. Check '
            'that it is a conjecture about the Setup that is worth stating: '
            'not false by an easy argument, not the conclusion of a reduction '
            'in other words, and not stronger than it needs to be.')


def describe_question(root: pathlib.Path, domain: str, question: str) -> str:
    """Returns the question as the agents read it.

    Args:
        root: Repository root.
        domain: The question's domain.
        question: Its id.

    Returns:
        Its label, id and title, then the text of its ``Question`` part, but
        none of its bounds. For the hypothesis of a reduction that no register
        has, what the reductions say of it.

    Raises:
        PipelineError: If the question is not open in the domain's register,
            nor the hypothesis of a reduction, or if its survey found no
            statement for it yet (``frontier.unstated``).
    """
    try:
        record = questions.load(root, domain).get(question)
    except questions.QuestionsError as error:
        raise pipeline.PipelineError(
            f'{questions.path(domain)}: {error}') from error
    claims = assumed_by(root, domain, question)
    if record is None and claims:
        return _describe_hypothesis(root, domain, question, claims)
    if record is None or record.get('status') != questions.OPEN:
        raise pipeline.PipelineError(f'"{question}" is not an open question in '
                                     f'{questions.path(domain)}')
    file = root / frontier.path(domain)
    text = file.read_text(encoding='utf-8') if file.is_file() else ''
    if question in frontier.unstated(text):
        raise pipeline.PipelineError(
            f'{frontier.path(domain)} lists "{question}" with no statement '
            f'yet ("{frontier.NO_STATEMENT}"): a challenge states what to '
            'prove or refute, so the question waits for a survey that can '
            'state it')
    part = frontier.question_part(text, question, frontier.QUESTION_PART)
    label = questions.label(record.get('number', 0))
    return '\n\n'.join(
        [f'Question {label} (`{question}`): {record.get("title", "")}'] +
        ([part] if part else []))


def _drafter_parts(subject: Subject) -> list[str]:
    """What the Modeler is asked to write, before the misreadings."""
    unit = subject.unit
    domain = domains.load(subject.root, unit.domain)
    json_file = challenges.json_file(unit.domain, unit.question)
    lean_file = challenges.lean_file(domain, unit.question)
    calibration = challenges.calibration_file(domain, unit.question)
    targets = challenges.calibration_json(unit.domain, unit.question)
    head = [f'Challenge: {unit.name}', subject.question]
    if subject.assumed:
        return head + [
            'Give this hypothesis its calibration, as `docs/domain_packs.md`, '
            '"Calibration of a challenge", and `agents/prompts/modeler.md`, '
            f'"Challenges", describe: the targets in {targets} and their '
            f'statements in {calibration}. Its statement stays as it was '
            f'submitted: change nothing in {json_file} or {lean_file}.'
        ]
    records = sources.challenge_path(unit.domain, unit.question)
    return head + [
        f'Draft the challenge of this open question: {json_file}, '
        f'{lean_file}, its calibration, {targets} and {calibration}, and the '
        f'records of its sources, {records}, as '
        '`docs/domain_packs.md`, "Challenges" and "Calibration of a '
        'challenge", and `agents/prompts/modeler.md`, "Challenges", describe. '
        'If they do not exist, scaffold them with `python -m loopgt '
        f'new-challenge {unit.domain} {unit.question} --kind {subject.kind}`; '
        'choose the kind that the question needs.',
        'Take every baseline from the literature: open the source, cite it '
        'with a link in the JSON file, and define its exact value in the '
        f'Lean file. Do not take a bound from {frontier.path(unit.domain)} '
        'or from the question above: the reviewer checks each baseline '
        'against the source you cite.',
        'If a solution of one direction would be an explicit instance, a '
        'lower bound that an instance attains or a counterexample to the '
        'conjecture, also write the challenge\'s certificate module, '
        f'{lean_certificates.lean_file(domain, unit.question)}, and its '
        'declaration, '
        f'{lean_certificates.declaration_file(unit.domain, unit.question)}: '
        'the data type of an instance, `check` by structural recursion and '
        'the statement of `check_sound`, whose proof you leave as `sorry` '
        '(`docs/domain_packs.md`, "Certificates checked in Lean"; '
        '`new-challenge --certificate <direction>` scaffolds them). It needs '
        'no review: a solution whose data `check` accepts is proved by the '
        'kernel, and a wrong module proves none.',
    ]


def drafter(subject: Subject, misreadings: str, objection: str) -> str:
    """Returns the Modeler's task.

    Args:
        subject: The challenge.
        misreadings: The misreadings of the question, as listed.
        objection: What the Modeler answers, or '' for a first draft.
    """
    parts = _drafter_parts(subject)
    parts.append(
        'Misreadings of the question, listed by an earlier run that did not '
        'see the challenge. Give each a "distinguish" target whose "note" '
        'names it, or say in your report why it cannot be stated from the '
        'challenge\'s definitions:\n\n' + misreadings)
    parts.append('Write no proof: a Prover proves the calibration after you.')
    if objection:
        records = sources.challenge_path(subject.unit.domain,
                                         subject.unit.question)
        unrecorded = (not subject.assumed and
                      not (subject.root / records).is_file())
        parts.append(
            'This is a revision round. Resolve the following, and say in your '
            'report how. Change only what the objection requires' +
            (f', and write {records}, which the challenge has not got yet'
             if unrecorded else '') + ':\n' + objection)
    parts.append(f'Do not commit. {pipeline.UNATTENDED}')
    return '\n\n'.join(parts)


def review_objection(subject: Subject) -> str:
    """Returns what the Modeler answers after a review that did not
    approve."""
    return ('The Setup Reviewer did not approve. Resolve every item under '
            f'"Required changes" in {subject.review_file}. Items under '
            '"Suggestions" are optional.')


def prover(subject: Subject, open_targets: dict[str, str]) -> str:
    """Returns the Prover's task.

    Args:
        subject: The challenge.
        open_targets: The targets that the audit does not prove, with their
            statuses.
    """
    unit = subject.unit
    domain = domains.load(subject.root, unit.domain)
    targets = {
        target.theorem: target for target in challenges.load(
            subject.root, unit.domain, unit.question).calibration or ()
    }
    lines = '\n'.join(f'*   `{name}` proves `{targets[name].statement}` '
                      f'({targets[name].kind}; now {status})'
                      for name, status in open_targets.items()
                      if name in targets)
    folder = challenges.calibration_proof_dir(domain, unit.question)
    soundness = (f'{lean_certificates.namespace(unit.domain, unit.question)}.'
                 f'{lean_certificates.SOUNDNESS}')
    certificate = [] if soundness not in open_targets else [
        f'Prove also `{soundness}` in '
        f'{lean_certificates.lean_file(domain, unit.question)} (now '
        f'{open_targets[soundness]}): what `check` accepts solves the '
        'direction that the certificate module serves. Change neither its '
        'statement nor `check` nor the data type; if `check` accepts data '
        'that does not solve it, report that instead.'
    ]
    return '\n\n'.join([
        f'Challenge: {unit.name}',
        f'Prove the calibration of the challenge {unit.name}: each theorem '
        f'below, in {folder}{challenges.CALIBRATION_PROOF}.lean, the module '
        f'{challenges.calibration_proof_module(domain, unit.question)}, in '
        'the namespace '
        f'{challenges.calibration_namespace(unit.domain, unit.question)}. '
        'Copy the header of '
        f'{challenges.calibration_file(domain, unit.question)} and import '
        f'{challenges.calibration_module(domain, unit.question)}; helper '
        f'lemmas go in the same folder ({folder}). Change no other file' +
        (' but the certificate module below' if certificate else '') +
        ': the pipeline restores the challenge\'s files and its '
        'calibration\'s if you do.',
        f'Targets that are not proved yet:\n{lines or "none"}',
        *certificate,
        'Use the three standard axioms alone: no `sorry`, no new axiom, no '
        f'native_decide. Check with `python -m loopgt audit {unit.domain}`. '
        'If a target is false, do not prove anything in its place: write why, '
        f'with the counterexample, to {PROVER_REPORT_NAME} in your run '
        'directory (`LOOPGT_RUN_DIR`), and write there too what you tried on '
        'a target you could not prove.',
        f'Do not commit. {pipeline.UNATTENDED}',
    ])


def audit_table(audit: dict[str, list[str]] | None) -> str:
    """Returns the audit of the calibration, as the reviewer reads it."""
    if not audit:
        return 'The audit has not proved the calibration.'
    return '\n'.join(['| Theorem | Status | Axioms |', '|---|---|---|'] + [
        f'| `{name}` | proved | {", ".join(axioms) or "none"} |'
        for name, axioms in audit.items()
    ])


def reviewer(subject: Subject, misreadings: str,
             audit: dict[str, list[str]] | None) -> str:
    """Returns the Setup Reviewer's task.

    Args:
        subject: The challenge.
        misreadings: The misreadings of the question, as listed.
        audit: The targets that the audit proves, with their axioms.
    """
    return '\n\n'.join([
        subject.question,
        f'Review the challenge {subject.unit.name} of this question: its '
        'statement against the question, each baseline against the source it '
        'cites, and its calibration against the misreadings below '
        '(agents/roles/setup_reviewer.md, "Challenges").',
        'Misreadings of the question, listed by an earlier run that did not '
        'see the challenge:\n\n' + misreadings,
        'The audit of the calibration, in the work tree you review:\n\n' +
        audit_table(audit),
        pipeline.UNATTENDED,
    ])
