"""The calibration of a sealed challenge: what ``auto-challenge`` adds for it.

A challenge that is sealed, not frozen, not stale and in the current layout,
with no calibration record in force (``attestations``), gets its calibration
without being unsealed (``challenge``, "Calibrating a sealed challenge"):
its content is fixed, and only its material, ``calibration.json`` and
``Calibration.lean``, may change. This module holds the rules of that mode,
which run no agent:

*   which sealed challenges the mode takes (``problem``);
*   the registration of the targets (``Registration``): after the first
    precheck that passes, each target's name, kind, side, note and the Lean
    text of its statement are registered. Later, a target may change once,
    keeping its name, kind and side; a target that is dropped or renamed,
    that changes its kind or side, or that changes a second time stops the
    pipeline for a person (``NeedsPerson``). A registration lasts one
    invocation of the pipeline, which holds it in memory: it is written to
    ``targets.json`` in the directory of the run after which it was made,
    for people to read, and never read back from ``runs/``, which an agent
    can write. The pipeline checks that the file still has the digest it
    wrote, and stops if a run changed it. Running the pipeline again, after
    a stop, a usage limit or a ``revoke``, registers the targets anew;
*   the Prover's verdicts on the targets, one line each in its report,
    ``TARGET <theorem>: proved|refuted|open`` (``verdicts``). A target counts
    as refuted only if the audit's program proves the theorem
    ``<theorem>_refuted`` of the statement ``<statement>_refuted``, the
    negation of the target's, which the pipeline writes into
    ``Calibration/Refuted.lean`` (``refutations``) and checks
    (``refuted``);
*   what a review of the calibration may send back to the Modeler: only
    required changes of the kind ``calibration``, and ``wording`` that names
    no protected file (``blocked``).

Everything else stops for a person: a refuted target, a misreading that the
sealed definitions cannot tell apart from the question (the Modeler writes
it to ``undistinguished.md`` in its run directory), a target that stays
open after its replacement, a review that rejects the calibration or asks
for another change, and a refusal of ``seal.attest``.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import json
import pathlib
import re

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import stall
from loopgt.records import ledger

# The record of the registered targets, in a run's directory.
TARGETS_RECORD = 'targets.json'
# What the Modeler writes in its run's directory about a misreading that the
# sealed definitions cannot tell apart from the question.
UNDISTINGUISHED_NAME = 'undistinguished.md'
# What the Prover writes in its run's directory, with its verdicts.
PROVER_REPORT_NAME = 'calibration_report.md'
# The Prover's verdict on a target.
PROVED = 'proved'
REFUTED = 'refuted'
OPEN = 'open'
VERDICTS = (PROVED, REFUTED, OPEN)
# The verdict of a review of the calibration that shows that the challenge
# may not say what its question asks.
REJECT = 'REJECT'
# The suffix of the negation of a target: its theorem and its statement.
REFUTED_SUFFIX = '_refuted'
# The module of the negations, below the calibration's proofs.
REFUTATIONS = 'Refuted'
# A verdict, as the Prover writes it, with or without Markdown around it.
_VERDICT = re.compile(
    r'^[\s>*_-]*TARGET\s+`?([\w.\'!?]+)`?\s*:[\s*_`]*(proved|refuted|open)\b',
    re.I | re.M)
# The start of a declaration of Lean, at the first column.
_DECLARATION = re.compile(
    r'^(?:@\[[^\]\n]*\]\s*)*(?:(?:noncomputable|private|protected|public)\s+)*'
    r'(?:def|abbrev|theorem|lemma|opaque|structure|inductive|class|instance)'
    r'\s+([^\s:({\[]+)', re.M)
# What a review of the calibration may send back to the Modeler.
_MODELER_KINDS = (stall.CALIBRATION, 'wording')


class NeedsPerson(pipeline.PipelineError):
    """The calibration of a sealed challenge stopped for a person.

    The calibration found something that only a change of the sealed
    challenge, or a person's judgement, could resolve (module docstring).
    ``auto-paper`` leaves the stage's branch aside and goes on. Its
    ``run_ids`` are the runs that the pipeline made before it stopped.
    """


def problem(root: pathlib.Path, unit: seal.Unit) -> str | None:
    """Says why the pipeline does not calibrate a challenge that is not a
    draft, or None if it does.

    Args:
        root: Repository root.
        unit: The challenge, sealed or frozen.

    Returns:
        None for a challenge at level ``agent``, in the current layout, whose
        seal records its imports, that is not stale and that has no
        calibration record in force; otherwise why not, and what a person
        does about it. The core decides (``seal.check_attestable``, which
        ``seal.attest`` asks first); the checks before it only choose the
        words.
    """
    if seal.uncalibrated(root, unit.name) is None:
        return 'it is calibrated'
    if seal.level(root, unit.name) == seal.HUMAN:
        return ('it is frozen, and a challenge is calibrated before it is '
                'frozen: the owner takes it out of FROZEN first')
    # Transitional, like the legacy layout and seals without imports: both
    # go once the seals are migrated.
    if challenges.legacy_calibration(root, unit.domain, unit.question):
        return ('its JSON file lists its calibration: the owner migrates the '
                'seals first (python -m loopgt migrate-seals)')
    try:
        found = freeze.read_lock(root)
    except ValueError as error:
        return str(error)
    if 'imports' not in found.units.get(unit.name, {}):
        return ('its seal records no imports: the owner migrates the seals '
                'first (python -m loopgt migrate-seals)')
    reasons = ledger.stale(root, unit.name)
    if reasons:
        return (f'it is stale ({"; ".join(reasons)}): the owner seals it '
                'again on what it imports now, or lowers what rests on it '
                '(docs/review_modes.md)')
    counted = [
        name for name, record in attestations.records(found, unit.name,
                                                      attestations.CALIBRATION)
        if freeze.record_in_force(root, found, name, record)
    ]
    if counted:
        return (f'its calibration {", ".join(counted)} is in force but does '
                f'not count ({seal.uncalibrated(root, unit.name)}): if only '
                'the published record of its review run is missing, the owner '
                'publishes it (python -m loopgt record-runs '
                f'{unit.domain} <run>); otherwise the owner revokes it '
                '(python -m loopgt revoke <key> --reason <text>), and the '
                'pipeline calibrates it again')
    try:
        seal.check_attestable(root, unit, found)
    except seal.SealError as error:
        return str(error)
    return None


def attestable(root: pathlib.Path, unit_name: str) -> bool:
    """Whether ``auto-challenge`` calibrates a challenge that is sealed
    (``problem``)."""
    try:
        unit = seal.parse_unit(unit_name)
    except seal.SealError:
        return False
    return (unit.kind == seal.CHALLENGE and
            seal.level(root, unit_name) == seal.AGENT and
            problem(root, unit) is None)


def cited_runs(root: pathlib.Path) -> set[str]:
    """Returns the review runs that a record of ``sealed.lock`` rests on.

    One review backs one record (``attestations``), so none of them backs
    another.
    """
    try:
        found = freeze.read_lock(root)
    except ValueError:
        return set()
    return {
        str(record['review'].get('run_id'))
        for record in found.attestations.values()
        if record.get('kind') != freeze.REVOKE and
        isinstance(record.get('review'), dict)
    }


def _names(statement: str) -> set[str]:
    """The names under which a file may declare a statement: its full name
    and every shorter one that ends it."""
    parts = statement.split('.')
    return {'.'.join(parts[start:]) for start in range(len(parts))}


def definition(text: str, statement: str) -> str:
    """Returns the Lean text that declares a statement, or ''.

    It is the declaration whose name ends the statement's full name, from
    its first line to the next line that starts at the first column, as
    Mathlib writes a declaration; its docstring is not part of it.

    Args:
        text: A Lean file, such as ``Calibration.lean``.
        statement: The statement's full name.
    """
    names = _names(statement)
    for found in _DECLARATION.finditer(text):
        if found.group(1) not in names:
            continue
        lines = text[found.start():].split('\n')
        kept = [lines[0]]
        for line in lines[1:]:
            if line[:1].strip():
                break
            kept.append(line)
        return '\n'.join(line.rstrip() for line in kept).strip()
    return ''


def current_targets(root: pathlib.Path, unit: seal.Unit) -> dict[str, dict]:
    """Returns the targets of a challenge's calibration as they are, by
    theorem: each one's kind, side, note, statement and the Lean text that
    declares the statement (``definition``).

    Raises:
        challenges.ChallengeError: If the challenge or its calibration
            cannot be read.
        domains.DomainError: If the domain does not load.
    """
    challenge = challenges.load(root, unit.domain, unit.question)
    lean = root / challenges.calibration_file(domains.load(root, unit.domain),
                                              unit.question)
    text = lean.read_text(encoding='utf-8') if lean.is_file() else ''
    return {
        target.theorem: {
            'kind': target.kind,
            'side': target.side,
            'note': target.note,
            'statement': target.statement,
            'lean': definition(text, target.statement),
        } for target in challenge.calibration or ()
    }


@dataclasses.dataclass
class Registration:
    """The registered targets of a sealed challenge's calibration.

    Attributes:
        path: Where it is written for people to read: ``targets.json`` in a
            run's directory (module docstring).
        unit: The challenge.
        content: The digests of the sealed content that it is about.
        targets: Each target as it was registered, by theorem
            (``current_targets``).
        replaced: Each target that changed since, as it is now.
        digest: The digest of the file as it was last written.
    """
    path: pathlib.Path
    unit: str
    content: dict[str, str]
    targets: dict[str, dict]
    replaced: dict[str, dict] = dataclasses.field(default_factory=dict)
    digest: str | None = None

    def save(self) -> None:
        """Writes the registration to its file.

        Raises:
            PipelineError: If a run changed the file since it was last
                written.
        """
        if self.digest is not None and (not self.path.is_file() or
                                        freeze.digest(
                                            self.path) != self.digest):
            raise pipeline.PipelineError(
                f'{self.unit}: a run changed the registration of its targets, '
                f'{self.path.name} in {self.path.parent.name}, which only the '
                'pipeline writes. Nothing is recorded')
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text(json.dumps(
            {
                'unit': self.unit,
                'content': self.content,
                'targets': self.targets,
                'replaced': self.replaced
            },
            indent=2) + '\n',
                             encoding='utf-8')
        self.digest = freeze.digest(self.path)


def register(root: pathlib.Path, unit: seal.Unit, content: dict[str, str],
             run_id: str) -> Registration:
    """Registers a challenge's targets as they are, and writes them in a
    run's directory.

    Raises:
        challenges.ChallengeError: As ``current_targets``.
        domains.DomainError: As ``current_targets``.
    """
    registration = Registration(root / paths.RUNS_DIR / run_id / TARGETS_RECORD,
                                unit.name, dict(content),
                                current_targets(root, unit))
    registration.save()
    return registration


def check_targets(root: pathlib.Path, unit: seal.Unit,
                  registration: Registration) -> None:
    """Compares a calibration's targets with their registration.

    A new target is registered as it is. A registered one that differs
    from its registration counts as replaced, once (module docstring); the
    registration notes it, and is saved.

    Raises:
        NeedsPerson: If a registered target is gone, changed its kind or
            its side, or changed again after its replacement.
        PipelineError: If a run changed the file of the registration.
        challenges.ChallengeError: As ``current_targets``.
        domains.DomainError: As ``current_targets``.
    """
    current = current_targets(root, unit)
    registered = registration.targets
    dropped = sorted(set(registered) - set(current))
    if dropped:
        raise NeedsPerson(
            f'{unit.name}: its calibration dropped or renamed the registered '
            f'targets {", ".join(dropped)}. Only a person drops a target of a '
            'sealed challenge: one that cannot be stated or proved may mean '
            'that the challenge does not say what its question asks')
    for name, entry in sorted(current.items()):
        first = registered.get(name)
        if first is None:
            registered[name] = entry
            continue
        if (entry['kind'], entry['side']) != (first['kind'], first['side']):
            raise NeedsPerson(
                f'{unit.name}: the registered target {name} changed its kind '
                'or its side; a target is replaced only by one of the same '
                'name, kind and side')
        if name in registration.replaced:
            if entry != registration.replaced[name]:
                raise NeedsPerson(
                    f'{unit.name}: the registered target {name} was replaced '
                    'twice; a target is replaced once, and a person decides '
                    'what comes after')
        elif entry != first:
            registration.replaced[name] = entry
    registration.save()


def replacements(registration: Registration | None) -> str:
    """Shows the targets that changed since their registration, the
    registered version beside the present one, for the reviewer; '' if
    none did."""
    if registration is None or not registration.replaced:
        return ''
    parts = []
    for name, now in sorted(registration.replaced.items()):
        first = registration.targets.get(name, {})
        parts.append(
            f'*   `{name}` ({now.get("kind")}), registered as '
            f'`{first.get("statement")}`' +
            (f', note "{first.get("note")}"' if first.get('note') else '') +
            f':\n\n```lean\n{first.get("lean") or "(not found)"}\n```\n\n'
            f'    and now `{now.get("statement")}`' +
            (f', note "{now.get("note")}"' if now.get('note') else '') +
            f':\n\n```lean\n{now.get("lean") or "(not found)"}\n```')
    return ('Targets that were replaced since they were registered, each '
            'once, the registered version first:\n\n' + '\n\n'.join(parts))


def undistinguished(root: pathlib.Path, run_id: str) -> str:
    """Returns what a Modeler's run wrote of the misreadings that the sealed
    definitions cannot tell apart from the question; '' if nothing."""
    path = root / paths.RUNS_DIR / run_id / UNDISTINGUISHED_NAME
    return path.read_text(encoding='utf-8').strip() if path.is_file() else ''


def verdicts(root: pathlib.Path, run_id: str) -> dict[str, str]:
    """Reads the Prover's verdict on each target (module docstring).

    The lines of its report, ``calibration_report.md`` in its run
    directory, count over those of its output; the last line of a target
    counts.

    Returns:
        ``proved``, ``refuted`` or ``open`` by theorem.
    """
    found = {}
    folder = root / paths.RUNS_DIR / run_id
    for name in (run_record.OUTPUT_NAME, PROVER_REPORT_NAME):
        path = folder / name
        if not path.is_file():
            continue
        text = path.read_text(encoding='utf-8', errors='replace')
        for theorem, verdict in _VERDICT.findall(text):
            found[theorem] = verdict.lower()
    return found


def refutations_file(domain: domains.Domain, question: str) -> str:
    """Returns the file of the negations of a calibration's targets."""
    return (f'{challenges.calibration_proof_dir(domain, question)}'
            f'{REFUTATIONS}.lean')


def refutations_module(domain: domains.Domain, question: str) -> str:
    """Returns the module of the negations of a calibration's targets."""
    return f'{challenges.calibration_module(domain, question)}.{REFUTATIONS}'


def refutations(root: pathlib.Path, unit: seal.Unit) -> str:
    """Returns the text of ``Calibration/Refuted.lean``: the statement
    ``<statement>_refuted``, the negation, of each target's statement.

    Raises:
        challenges.ChallengeError: If the calibration cannot be read.
        domains.DomainError: If the domain does not load.
    """
    domain = domains.load(root, unit.domain)
    challenge = challenges.load(root, unit.domain, unit.question)
    space = challenges.calibration_namespace(unit.domain, unit.question)
    statements = sorted(
        {target.statement for target in challenge.calibration or ()})
    lines = [
        'module', '',
        f'public import {challenges.calibration_module(domain, unit.question)}',
        '', '/-!', f'# Negations of the calibration of `{unit.name}`', '',
        'Written by `auto-challenge`, and checked by it: each statement of '
        '`Calibration.lean`, `S`,',
        'has its negation here, `S_refuted`. A Prover that finds a target '
        'false proves the theorem',
        '`<theorem>_refuted` of it in `Calibration/Proof.lean`. Change nothing '
        'in this file.', '-/', '', '@[expose] public section', '',
        f'namespace {space}', ''
    ]
    for statement in statements:
        short = statement.removeprefix(f'{space}.')
        lines += [
            f'/-- The negation of `{short}`. -/',
            f'def {short}{REFUTED_SUFFIX} : Prop := ¬ {short}', ''
        ]
    lines.append(f'end {space}')
    return '\n'.join(lines) + '\n'


def drop_unused_refutations(root: pathlib.Path, unit: seal.Unit) -> None:
    """Removes ``Calibration/Refuted.lean`` if no other file of the
    calibration's proofs names its module."""
    domain = domains.load(root, unit.domain)
    name = refutations_file(domain, unit.question)
    module = refutations_module(domain, unit.question)
    folder = challenges.calibration_proof_dir(domain, unit.question)
    for other in freeze.expand_entries(root, [folder]):
        if other != name and module in (root / other).read_text(
                encoding='utf-8', errors='replace'):
            return
    (root / name).unlink(missing_ok=True)


def refuted(root: pathlib.Path, unit: seal.Unit,
            target: challenges.CalibrationTarget,
            runner: lean_audit.Runner) -> bool:
    """Whether the audit's program proves a target's negation.

    It builds the calibration's proof module and checks the theorem
    ``<theorem>_refuted`` against the statement ``<statement>_refuted``,
    which must come from ``Calibration/Refuted.lean``, with the three
    standard axioms alone (``lean_audit``).
    """
    domain = domains.load(root, unit.domain)
    proof_module = challenges.calibration_proof_module(domain, unit.question)
    module = refutations_module(domain, unit.question)
    negation = domains.Target(f'{target.theorem}{REFUTED_SUFFIX}',
                              f'{target.statement}{REFUTED_SUFFIX}',
                              'refutation', unit.name)
    try:
        returncode, _ = runner(['lake', 'build', proof_module], root)
        if returncode != 0:
            return False
        returncode, output = runner(
            lean_audit.check_command(negation, [
                module,
                challenges.calibration_module(domain, unit.question),
                proof_module
            ]), root)
    except lean_audit.LeanNotFoundError:
        return False
    report = lean_audit.parse_report(output) if returncode == 0 else None
    if (report is None or report.get('status') != lean_audit.CHECKED or
            report.get(lean_audit.STATEMENT_MODULE) != module):
        return False
    axioms = report.get('axioms')
    return isinstance(axioms, list) and all(
        isinstance(entry, dict) and
        entry.get('name') in lean_audit.STANDARD_AXIOMS for entry in axioms)


def after_prover(root: pathlib.Path, unit: seal.Unit, run_id: str,
                 open_targets: Mapping[str,
                                       str], registration: Registration | None,
                 runner: lean_audit.Runner, log: pipeline.Log) -> str:
    """Says what the Prover's run means for a sealed challenge's calibration
    (module docstring).

    Args:
        root: Repository root.
        unit: The challenge.
        run_id: The Prover's run.
        open_targets: The targets that the audit does not prove after the
            run, with their statuses.
        registration: The registered targets.
        runner: Runs Lean, for the check of a refutation.
        log: Receives progress lines.

    Returns:
        What goes back to the Modeler: the targets to replace, once, with
        the Prover's report; '' once every target is proved.

    Raises:
        NeedsPerson: If a target is refuted, or is open after its
            replacement.
    """
    targets = challenges.load(root, unit.domain, unit.question).calibration
    said = verdicts(root, run_id)
    refuted_targets = [
        target.theorem
        for target in targets or ()
        if said.get(target.theorem) == REFUTED and
        refuted(root, unit, target, runner)
    ]
    drop_unused_refutations(root, unit)
    if refuted_targets:
        raise NeedsPerson(
            f'{unit.name}: the audit proves the negation of its calibration '
            f'targets {", ".join(refuted_targets)}. The sealed definitions, '
            'or those targets, are wrong: a person decides which, and whether '
            'to unseal the challenge')
    claimed = sorted(name for name in open_targets if said.get(name) == REFUTED)
    if claimed:
        log(f'{unit.name}: the audit does not prove the negation of '
            f'{", ".join(claimed)}, so they count as open')
    if not open_targets:
        return ''
    again = sorted(
        name for name in open_targets
        if registration is not None and name in registration.replaced)
    if again:
        raise NeedsPerson(
            f'{unit.name}: its calibration targets {", ".join(again)} are not '
            'proved after their replacement, and a target is replaced once: '
            'a person decides what comes next')
    report = root / paths.RUNS_DIR / run_id / PROVER_REPORT_NAME
    told = (report.read_text(
        encoding='utf-8').strip() if report.is_file() else '')
    return ('A Prover could not prove these calibration targets: ' +
            ', '.join(f'`{name}` ({said.get(name, OPEN)}, audit: {status})'
                      for name, status in open_targets.items()) +
            '. The challenge is sealed, so its definitions stay: replace each '
            'target, once, by one of the same name and kind on a smaller '
            'instance. The Prover\'s report' +
            (f':\n\n{told}' if told else ' is empty.'))


def answer(root: pathlib.Path, unit: seal.Unit, review_file: str) -> None:
    """Checks that a review of the calibration that does not approve asks
    the Modeler for what it may change (module docstring).

    Raises:
        NeedsPerson: If the review rejects the calibration, or asks for a
            change that a calibration alone cannot make (``blocked``).
    """
    path = root / review_file
    if seal.verdict(path) == REJECT:
        raise NeedsPerson(
            f'{unit.name}: the review of its calibration rejects it '
            f'({review_file}): the calibration shows that the challenge may '
            'not say what its question asks. A person reads it')
    text = path.read_text(encoding='utf-8') if path.is_file() else ''
    found = blocked(root, unit, stall.required_changes(text))
    if found:
        raise NeedsPerson(
            f'{unit.name}: the review of its calibration ({review_file}) asks '
            'for changes that a calibration alone cannot make: ' +
            '; '.join(f'[{change.kind}] {change.title}' for change in found) +
            '. A person decides whether the sealed challenge changes')


def _names_protected(root: pathlib.Path, unit: seal.Unit, text: str) -> bool:
    """Whether a text names a protected file: by its path, or by its name
    unless that is the name of a file of the challenge's material."""
    own = {
        pathlib.PurePosixPath(name).name
        for name in seal.material_files(root, unit)
    }
    for name in freeze.protected_files(root):
        if name in text:
            return True
        base = pathlib.PurePosixPath(name).name
        if base not in own and re.search(
                rf'(?<![\w.-]){re.escape(base)}(?![\w-])', text):
            return True
    return False


def blocked(root: pathlib.Path, unit: seal.Unit,
            changes: Sequence[stall.Change]) -> list[stall.Change]:
    """Returns the required changes of a review of the calibration that the
    Modeler may not make (module docstring): all but those of the kind
    ``calibration`` and the ``wording`` that names no protected file."""
    return [
        change for change in changes if change.kind not in _MODELER_KINDS or
        (change.kind == 'wording' and
         _names_protected(root, unit, change.text or change.title))
    ]
