"""A minimal repository on disk, for tests that need domains and runs."""

from collections.abc import Callable, Sequence
import json
import pathlib
import secrets
import shutil
import tempfile
import unittest
from unittest import mock

from loopgt.bot import github_app
from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.records import sources
from loopgt.records import unit_runs
from tests import fake_lean
from tests import git_fixture

# Every row passes an effort; the fake one through its environment, so that
# its command line stays the executable and the launch line.
EFFORT_RULE = backends.Rule(when=('always',),
                            settings={},
                            arguments=(),
                            environment={'FAKE_EFFORT': '{effort}'})
BACKEND = backends.Backend(name='fake',
                           description='',
                           executable='fake-agent',
                           protocols=('openai-responses',),
                           rules=(EFFORT_RULE,),
                           efforts=('low', 'high'),
                           default_effort='high')
ENVIRON = {'LOOPGT_BACKEND': 'fake'}

BOT = github_app.AppConfig(app_id=42,
                           slug='example-bot',
                           owner='someone',
                           repository='o/r',
                           installation_id=7,
                           bot_user_id=99)

_ROLES = ('modeler', 'setup_reviewer', 'reviewer', 'prover', 'researcher',
          'explorer', 'solver')
# When the units that the helpers seal as given were sealed.
SEALED_AT = '2026-12-01T00:00:00+00:00'
_LEAN_BASE = 'lean/LoopGT/Domains'
# What starts every Lean file that the helpers write: each is a module, as
# the Lean lint asks of every file that agents write (``ci.gate.lean_lint``).
LEAN_HEADER = 'module\n\n'


def module_text(text: str) -> str:
    """Returns the text of a Lean file as a module, ``module`` first."""
    return text if text.startswith('module') else LEAN_HEADER + text


class TestCase(unittest.TestCase):
    """A test case with a fresh fake repository in ``self.root``."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        make(self.root)


def make(root: pathlib.Path) -> None:
    """Creates roles, a backend table and a locked verification layer."""
    roles = root / 'agents' / 'roles'
    roles.mkdir(parents=True)
    for role in _ROLES:
        (roles / f'{role}.md').write_text(f'# Role: {role}\n')
    (root / 'agents' / 'backends.json').write_text(
        json.dumps({
            'backends': {
                'fake': {
                    'executable':
                        'fake-agent',
                    'protocols': ['openai-responses'],
                    'effort': {
                        'levels': ['low', 'high'],
                        'default': 'high'
                    },
                    'rules': [{
                        'when': 'always',
                        'environment': {
                            'FAKE_EFFORT': '{effort}'
                        },
                    }] + [{
                        'when': level,
                        'arguments': [f'--{level}'],
                    } for level in backends.PERMISSIONS],
                }
            }
        }))
    (root / 'verifier.py').write_text('VERSION = 1\n')
    (root / 'FROZEN').write_text('verifier.py\n')
    freeze.lock(root)


def write_domain(root: pathlib.Path,
                 name: str = 'toy',
                 kinds: Sequence[str] = ('nonempty', 'calibration'),
                 setup_text: str = 'def setup := 1\n') -> None:
    """Writes a draft domain pack with one target per kind."""
    camel = name.capitalize()
    pack = root / 'domains' / name
    pack.mkdir(parents=True, exist_ok=True)
    (pack / 'domain.json').write_text(
        json.dumps({
            'name':
                name,
            'title':
                'A toy domain',
            'lean_module':
                f'LoopGT.Domains.{camel}',
            'result_classes': ['property'],
            'targets': [{
                'theorem': f'LoopGT.{camel}.{kind}',
                'statement': f'LoopGT.{camel}.Stmt_{kind}',
                'kind': kind,
            } for kind in kinds],
        }))
    lean = root / _LEAN_BASE / camel
    lean.mkdir(parents=True, exist_ok=True)
    (lean / 'Setup.lean').write_text(module_text(setup_text))
    (lean / 'Statements.lean').write_text(
        module_text('def Stmt_x : Prop := True\n'))


def claim_names(domain: str = 'toy',
                claim: str = 'better_bound',
                namespaced: bool = False) -> tuple[str, str]:
    """Returns the theorem and the statement that ``write_claim`` names.

    Args:
        domain: The claim's domain.
        claim: The claim's name.
        namespaced: Whether they are in the claim's namespace,
            ``LoopGT.<Domain>.<Claim>``, as the strict rules of the gate
            require, or in the domain's.
    """
    prefix = f'LoopGT.{domain.capitalize()}.'
    if namespaced:
        prefix += ''.join(part.capitalize() for part in claim.split('_')) + '.'
    return f'{prefix}{claim}', f'{prefix}Stmt_{claim}'


def write_claim(root: pathlib.Path,
                domain: str = 'toy',
                claim: str = 'better_bound',
                namespaced: bool = False) -> None:
    """Writes a draft claim: its target file and its Lean statement file."""
    camel_domain = domain.capitalize()
    camel_claim = ''.join(part.capitalize() for part in claim.split('_'))
    theorem, statement = claim_names(domain, claim, namespaced)
    claims = root / 'domains' / domain / 'claims'
    claims.mkdir(parents=True, exist_ok=True)
    (claims / f'{claim}.json').write_text(
        json.dumps({
            'theorem': theorem,
            'statement': statement,
        }))
    lean = root / _LEAN_BASE / camel_domain / 'Claims'
    lean.mkdir(parents=True, exist_ok=True)
    (lean / f'{camel_claim}.lean').write_text(
        module_text('def Stmt_claim : Prop := True\n'))


BASELINE = ('A. Smith, A bound, Journal of Bounds 2010, Theorem 1, '
            'https://example.org/bound')


def write_question(root: pathlib.Path,
                   domain: str = 'toy',
                   question: str = 'worst_ratio',
                   status: str = 'open',
                   number: int = 1) -> None:
    """Adds a question to a domain's register."""
    register = root / 'domains' / domain / 'questions.json'
    found = json.loads(register.read_text()) if register.is_file() else {}
    found[question] = {
        'number': number,
        'title': f'The question {question}',
        'listed': '2026-11-30',
        'status': status,
    }
    if status == 'known':
        found[question]['source'] = BASELINE
    register.write_text(json.dumps(found, indent=2) + '\n')


def calibration_namespace(question: str = 'worst_ratio',
                          domain: str = 'toy') -> str:
    """The namespace of a challenge's calibration."""
    camel = ''.join(part.capitalize() for part in question.split('_'))
    return f'LoopGT.{domain.capitalize()}.Challenges.{camel}.Calibration'


def calibration_record(
    question: str = 'worst_ratio',
    kind: str = 'bound',
    domain: str = 'toy',
    sides: Sequence[str] = ('lower',)) -> list[dict]:
    """Returns a calibration with every kind that a challenge needs: a bound
    with these sides, or a conjecture."""
    space = calibration_namespace(question, domain)

    def target(name: str, kind_of: str, **fields) -> dict:
        return {
            'theorem': f'{space}.{name}',
            'statement': f'{space}.Stmt_{name}',
            'kind': kind_of,
            **fields
        }

    found = []
    if kind == 'bound':
        for side in sides:
            found.append(target(f'{side}Monotone', 'monotone', side=side))
            if side == 'upper':
                found.append(
                    target('upperFloor', 'floor', side=side, source=BASELINE))
    else:
        found.append(target('inhabited', 'witness'))
    found.append(
        target('notTheMisreading',
               'distinguish',
               note='a bound that every instance attains'))
    return found


def challenge_record(question: str = 'worst_ratio',
                     kind: str = 'bound',
                     calibrated: bool = True) -> dict:
    """Returns a well-formed record of a challenge of ``toy``, with the
    targets of its calibration under ``calibration`` unless told otherwise.

    ``write_challenge`` writes those targets to
    ``<question>/calibration.json``, and the rest to the JSON file.
    """
    record = {'question': question, 'kind': kind}
    if kind == 'bound':
        record['lower'] = {
            'predicate': 'RaisesLowerBound',
            'type': 'Rat',
            'baseline': BASELINE,
        }
    if calibrated:
        record['calibration'] = calibration_record(question, kind)
    return record


def write_targets(root: pathlib.Path,
                  targets: object,
                  domain: str = 'toy',
                  question: str = 'worst_ratio') -> str:
    """Writes a calibration's ``<question>/calibration.json``.

    Returns:
        Its path, from the root.
    """
    name = challenges.calibration_json(domain, question)
    (root / name).parent.mkdir(parents=True, exist_ok=True)
    (root / name).write_text(
        json.dumps({
            'challenge': f'{domain}@{question}',
            'targets': targets
        },
                   indent=2) + '\n')
    return name


def write_challenge(root: pathlib.Path,
                    domain: str = 'toy',
                    question: str = 'worst_ratio',
                    record: dict | None = None) -> list[str]:
    """Writes a draft challenge: its JSON file and its Lean file, and if the
    record has a calibration, its ``calibration.json``, its statements and
    their proofs.

    Args:
        root: Repository root.
        domain: The challenge's domain.
        question: The question's id.
        record: As ``challenge_record`` returns it; by default that.

    Returns:
        The paths of the unit's files, from the root: its JSON and Lean
        files.
    """
    camel_domain = domain.capitalize()
    camel = ''.join(part.capitalize() for part in question.split('_'))
    record = dict(record or challenge_record(question))
    json_file = f'domains/{domain}/challenges/{question}.json'
    lean_file = f'{_LEAN_BASE}/{camel_domain}/Challenges/{camel}.lean'
    calibrated = 'calibration' in record
    targets = record.pop('calibration', None)
    if calibrated:
        write_targets(root, targets, domain, question)
    (root / json_file).parent.mkdir(parents=True, exist_ok=True)
    (root / json_file).write_text(json.dumps(record, indent=2) + '\n')
    (root / lean_file).parent.mkdir(parents=True, exist_ok=True)
    namespace = f'LoopGT.{camel_domain}.Challenges.{camel}'
    (root / lean_file).write_text(
        module_text(f'namespace {namespace}\n\n'
                    f'def lower (c : Rat) : Prop := True\n\nend {namespace}\n'))
    if isinstance(targets, list):
        write_calibration(root, targets, domain, question)
    return [json_file, lean_file]


def write_calibration(root: pathlib.Path,
                      targets: list,
                      domain: str = 'toy',
                      question: str = 'worst_ratio') -> str:
    """Writes the statements of a calibration's targets and their proofs.

    Returns:
        The path of the statements' file, from the root.
    """
    camel = ''.join(part.capitalize() for part in question.split('_'))
    folder = f'{_LEAN_BASE}/{domain.capitalize()}/Challenges/{camel}'
    statements = f'{folder}/Calibration.lean'
    proofs = f'{folder}/Calibration/Proof.lean'
    targets = [
        target for target in targets if isinstance(target, dict) and
        'theorem' in target and 'statement' in target
    ]
    (root / proofs).parent.mkdir(parents=True, exist_ok=True)
    (root / statements).write_text(LEAN_HEADER + ''.join(
        f'def {target["statement"]} : Prop := True\n' for target in targets))
    (root / proofs).write_text(LEAN_HEADER + ''.join(
        f'theorem {target["theorem"]} : {target["statement"]} := trivial\n'
        for target in targets))
    return statements


def calibrate(root: pathlib.Path,
              question: str = 'worst_ratio',
              kind: str = 'conjecture',
              domain: str = 'toy') -> None:
    """Gives a challenge a calibration of every kind it needs, and changes
    nothing else of it, as the Modeler does for a reduction's hypothesis:
    its ``calibration.json``, its statements and their proofs."""
    targets = calibration_record(question, kind, domain)
    write_targets(root, targets, domain, question)
    write_calibration(root, targets, domain, question)


def write_misreadings(root: pathlib.Path,
                      unit: str = 'toy@worst_ratio',
                      text: str = '1.  A bound that every instance attains.',
                      run_id: str = '20261201T000000Z-misreadings') -> None:
    """Records a list of a challenge's misreadings, as its misreading run
    leaves it (``challenge.last_misreadings``)."""
    folder = root / 'runs' / run_id
    folder.mkdir(parents=True, exist_ok=True)
    (folder / 'misreadings.json').write_text(
        json.dumps({
            'unit': unit,
            'misreadings': text
        }))


# A checker of the toy domain: an instance, a number, is above the value.
CHECKERS = """import fractions

def _big(data):
    value = fractions.Fraction(data['value'])
    number = fractions.Fraction(data['number'])
    return number > value, f'{number} > {value}'

CHECKERS = {'big_instance': _big}
"""


def certificate(value: str, number: str, kind: str = 'big_instance') -> dict:
    """Returns a certificate of the toy checker."""
    return {
        'domain': 'toy',
        'type': kind,
        'claim': f'{number} is above {value}.',
        'data': {
            'value': value,
            'number': number
        }
    }


def write_checkers(root: pathlib.Path) -> None:
    """Writes the toy checker with one valid and one forged fixture."""
    pack = root / 'domains' / 'toy'
    (pack / 'checkers.py').write_text(CHECKERS)
    for kind, number in (('valid', '3'), ('forged', '1')):
        (pack / 'fixtures' / kind).mkdir(parents=True, exist_ok=True)
        (pack / 'fixtures' / kind / 'one.json').write_text(
            json.dumps(certificate('2', number)))


# The certificate module of ``toy@worst_ratio`` (``lean_certificates``).
CERTIFICATE_MODULE = f'{_LEAN_BASE}/Toy/Challenges/WorstRatio/Certificate.lean'
CERTIFICATE_DECLARATION = 'domains/toy/challenges/worst_ratio/certificate.json'


def write_certificate_module(root: pathlib.Path, side: str = 'lower') -> None:
    """Writes a certificate module of ``toy@worst_ratio``, of one direction,
    and its declaration: an object ``{"xs": [...], "size": n}``."""
    declaration = {'challenge': 'toy@worst_ratio', 'side': side}
    path = root / CERTIFICATE_DECLARATION
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({**declaration, 'objects': [['xs', 'size']]}))
    path = root / CERTIFICATE_MODULE
    path.parent.mkdir(parents=True, exist_ok=True)
    namespace = 'LoopGT.Toy.Challenges.WorstRatio.Certificate'
    path.write_text(f'{LEAN_HEADER}namespace {namespace}\n\nend {namespace}\n')


def write_solvable(root: pathlib.Path,
                   kind: str = 'bound',
                   lower: str | None = 'RaisesLowerBound',
                   upper: bool = True,
                   value_type: str = 'Rat',
                   certified: bool = False,
                   migrated: bool = False) -> None:
    """Writes a sealed Setup, an open question and its sealed, calibrated
    challenge.

    Args:
        root: Repository root.
        kind: The challenge's kind.
        lower: For a bound, the predicate of its lower side; None for none.
        upper: For a bound, whether it has an upper side.
        value_type: The type of the sides' values.
        certified: The Setup has the toy checker, and the lower side takes
            its certificates above the threshold 1.
        migrated: Seal the challenge as the one migration of the seals left
            a challenge sealed before the records of evidence
            (``migrated_seal``).
    """
    write_domain(root)
    if certified:
        write_checkers(root)
    seal.seal(root, 'toy', review(root, 'toy').run_id, runner=lean_ok)
    write_question(root)
    record = {'question': 'worst_ratio', 'kind': kind}
    sides = {'lower': lower, 'upper': 'LowersUpperBound' if upper else None}
    for side, predicate in sides.items():
        if kind == 'bound' and predicate:
            record[side] = {
                'predicate': predicate,
                'type': value_type,
                'baseline': BASELINE
            }
    if certified:
        record['lower']['certificate'] = {
            'type': 'big_instance',
            'threshold': '1'
        }
    record['calibration'] = calibration_record(
        kind=kind, sides=[side for side in sides if side in record])
    write_challenge(root, record=record)
    if migrated:
        migrated_seal(root, 'toy@worst_ratio')
        return
    # Sealed in the past, so that a test that seals it again records its
    # calibration under another key.
    run_id = review(root, 'toy@worst_ratio').run_id
    with at(SEALED_AT):
        seal.seal(root, 'toy@worst_ratio', run_id, runner=lean_from_proved_file)


def publish_run(root: pathlib.Path, run_id: str) -> None:
    """Records and publishes a review run in the directory of the unit it
    reviewed (``attestations.unit_home``), as the pipelines do with the runs
    of their rounds (``unit_runs.record_runs``): the ledger, the index and
    the gate read a run there, never in ``runs/``."""
    record = json.loads((root / 'runs' / run_id / 'run.json').read_text())
    unit_dir = attestations.unit_home(record['reviewed_unit'])
    (root / unit_dir).mkdir(parents=True, exist_ok=True)
    unit_runs.record_runs(root, unit_dir, [(run_id, None)])


def write_run(root: pathlib.Path,
              unit_name: str,
              publish: bool = True,
              **fields) -> str:
    """Writes the record of a completed review run of a unit by hand.

    The launcher writes the records of the runs that ``review`` makes. This
    writes one as a run made before runs recorded what a review saw, with
    ``reviewed_files`` the unit's files as they are, unless ``fields`` say
    otherwise, and publishes it (``publish_run``) unless ``publish`` is
    False.

    Returns:
        The run's id.
    """
    unit = seal.parse_unit(unit_name)
    run_id = (f'20261201T000000Z-{unit.reviewer_role}-fake-'
              f'{secrets.token_hex(2)}')
    record = {
        'run_id': run_id,
        'status': 'completed',
        'role': unit.reviewer_role,
        'backend': 'fake',
        'model': None,
        'endpoint': None,
        'reviewed_unit': unit_name,
        'reviewed_files': seal.hashes(root, unit),
        **fields
    }
    folder = root / 'runs' / run_id
    folder.mkdir(parents=True, exist_ok=True)
    (folder / 'run.json').write_text(json.dumps(record, indent=2) + '\n')
    if publish:
        publish_run(root, run_id)
    return run_id


def hand_seal(root: pathlib.Path,
              unit_name: str,
              run_fields: dict | None = None,
              imports: dict | None = None) -> dict:
    """Seals a unit by hand, with none of the checks of ``seal``.

    The review file approves, and the run that wrote it recorded the unit's
    files, but not the fields that runs record now (``write_run``), as runs
    did before the records of evidence. The entry records what the unit
    imports, or nothing if that cannot be read, unless ``imports`` says
    otherwise, and no record of evidence.

    Args:
        root: Repository root.
        unit_name: The unit.
        run_fields: More fields of the review run's record.
        imports: The entry's imports.

    Returns:
        The entry.
    """
    unit = seal.parse_unit(unit_name)
    review_path = root / seal.review_file(unit)
    review_path.parent.mkdir(parents=True, exist_ok=True)
    review_path.write_text('Looks right.\n\nVERDICT: APPROVE\n')
    run_id = write_run(root, unit_name, **(run_fields or {}))
    if imports is None:
        try:
            imports = seal.imports(root, unit)
        except (seal.SealError, domains.DomainError):
            imports = {}
    entry = {
        'kind': unit.kind,
        'domain': unit.domain,
        'sealed_at': SEALED_AT,
        'files': seal.hashes(root, unit),
        'imports': imports,
        'review': {
            'run_id': run_id,
            'backend': 'fake',
            'model': None,
            'endpoint': None,
            'file': seal.review_file(unit),
            'sha256': freeze.digest(review_path),
        },
    }
    found = freeze.read_lock(root)
    freeze.write_lock(
        root,
        freeze.Lock(freeze.SCHEMA, {
            **found.units, unit_name: entry
        }, found.attestations))
    return entry


def migrated_seal(root: pathlib.Path, unit_name: str) -> tuple[str, dict]:
    """Seals a calibrated challenge as the one migration of the seals left
    one sealed before the records of evidence.

    Its review run saw its JSON file with the targets of its calibration
    inside, under ``calibration``, its Lean file and ``Calibration.lean``,
    and recorded those files alone (``write_run``). Its seal holds its
    content as it is now, with its imports, and a record of origin
    ``migrate`` holds the audit of its calibration, every target proved
    from no axiom, recorded at the seal's time.

    Returns:
        The record's key and the record.
    """
    unit = seal.parse_unit(unit_name)
    json_file = root / challenges.json_file(unit.domain, unit.question)
    statements = challenges.calibration_file(domains.load(root, unit.domain),
                                             unit.question)
    proofs = challenges.calibration_proof_dir(domains.load(root, unit.domain),
                                              unit.question)
    now = json_file.read_text()
    targets = json.loads(
        (root /
         challenges.calibration_json(unit.domain, unit.question)).read_text())
    json_file.write_text(
        json.dumps({
            **json.loads(now), 'calibration': targets['targets']
        },
                   indent=2) + '\n')
    seen = {
        **seal.hashes(root, unit), statements: freeze.digest(root / statements)
    }
    json_file.write_text(now)
    entry = hand_seal(root, unit_name, run_fields={'reviewed_files': seen})
    record = {
        'kind': attestations.CALIBRATION,
        'unit': unit_name,
        'origin': attestations.MIGRATE,
        'recorded_at': attestations.canonical_time(SEALED_AT),
        'content': entry['files'],
        'imports': seal.material_imports(root, unit),
        'files': seal.material_hashes(root, unit),
        'review': entry['review'],
        'audit': {
            'proofs': {
                name: freeze.digest(root / name)
                for name in freeze.expand_entries(root, [proofs])
            },
            'proved': {
                target['theorem']: [] for target in targets['targets']
            }
        },
        'migrated_from': seen,
    }
    key = attestations.key_of(record)
    found = freeze.read_lock(root)
    freeze.write_lock(
        root,
        freeze.Lock(found.schema, found.units, {
            **found.attestations, key: record
        }))
    return key, record


def source(**fields) -> dict:
    """Returns a complete source record of a result."""
    return {
        'authors': ['A. Smith'],
        'title': 'A bound',
        'venue': 'Journal of Bounds 1, 1-10',
        'year': 2010,
        'doi': None,
        'arxiv': None,
        'links': ['https://example.org/bound'],
        'read': 'full',
        'uses': [{
            'role': 'lower_bound',
            'place': 'Theorem 1',
            'value': '1'
        }],
        **fields
    }


def write_sources(directory: pathlib.Path, *records: dict) -> None:
    """Writes the source records of a result, by default one."""
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'sources.json').write_text(
        sources.render(records or (source(),)))


def write_model_sources(root: pathlib.Path, domain: str = 'toy') -> None:
    """Writes the source records of a model: one source, with no uses."""
    record = source()
    del record['uses']
    write_sources(root / 'domains' / domain, record)


def result_record(verdict: str | None,
                  research_run: str | None = None,
                  review_run: str | None = None,
                  grade: str | None = None,
                  status: str = 'candidate',
                  namespaced: bool = False) -> str:
    """Returns a result.json for the claim that ``write_claim`` writes."""
    return json.dumps({
        'id': 'better_bound',
        'domain': 'toy',
        'result_class': 'bound',
        'claim': 'A better bound.',
        'trust_level': 'L1',
        'status': status,
        'lean_theorem': claim_names(namespaced=namespaced)[0],
        'certificates': [],
        'review_verdict': verdict,
        'review_significance': grade,
        'human_signoff': None,
        'research_run': research_run,
        'review_run': review_run,
    })


def review(root: pathlib.Path,
           unit_name: str,
           verdict: str = 'APPROVE',
           during: Callable[[pathlib.Path], None] | None = None,
           role: str | None = None,
           significance: str | None = None,
           body: str = 'Looks right.',
           review_kind: str = attestations.CONTENT_REVIEW,
           publish: bool | None = None) -> run_record.RunRecord:
    """Runs a stand-in reviewer on a unit and returns the run record.

    The launcher records what the run saw and the digest of its review file,
    as for any review run, and the run of a Setup or a challenge is
    published (``publish_run``), as ``auto-setup`` and ``auto-challenge``
    record theirs.

    Args:
        root: Repository root.
        unit_name: The unit to review.
        verdict: The verdict the stand-in writes; '' writes no review file.
        during: Extra action the stand-in performs, given the root.
        role: Role to play; defaults to the unit's reviewing role.
        significance: The grade written on the line before the verdict.
            Defaults to ``SUBSTANTIVE`` for a claim and to none for a Setup;
            '' writes none, as a review under the earlier rubric did.
        body: The text of the review before the grade and the verdict.
        review_kind: ``content``, or ``calibration`` for a review of a
            challenge's calibration alone, whose file is
            ``<question>/calibration_review_agent.md``.
        publish: Whether to publish the run; False leaves it in ``runs/``
            alone, where no judgment reads it. By default, all but a
            claim's: ``auto-research`` records a claim's review run with its
            research run, which a test writes as it needs.
    """
    unit = seal.parse_unit(unit_name)
    if significance is None:
        significance = 'SUBSTANTIVE' if unit.kind == seal.CLAIM else ''
    grade = f'SIGNIFICANCE: {significance}\n' if significance else ''
    if review_kind == attestations.CALIBRATION_REVIEW:
        name = challenges.calibration_review_file(unit.domain, unit.question)
    else:
        name = seal.review_file(unit)

    def executor(argv, cwd, env, stdin):
        del argv, env, stdin  # Unused.
        if during is not None:
            during(cwd)
        if verdict:
            path = cwd / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f'{body}\n\n{grade}VERDICT: {verdict}\n')
        return 0

    record = runner.run(root,
                        role or unit.reviewer_role,
                        BACKEND,
                        backends.Settings(),
                        run_record.RunOptions(review_unit=unit_name,
                                              review_kind=review_kind),
                        executor=executor,
                        environ={})
    if publish or (publish is None and unit.kind != seal.CLAIM):
        publish_run(root, record.run_id)
    return record


def at(moment: str):
    """Returns a patch under which seals and records note the time
    ``moment``, such as ``2027-01-01T00:00:00+00:00``.

    A record's key holds its time in seconds, so a test that records twice
    for one unit within a second gives the second record a later time.
    """
    return mock.patch.object(attestations, 'utc_now', return_value=moment)


def lean_ok(command, cwd):
    """A Lean runner whose builds always succeed."""
    del command, cwd  # Unused.
    return 0, ''


PROVED_FILE = 'proved.txt'


def checked_output(*axioms: str,
                   module: str = 'Init.Core',
                   command: Sequence[str] | None = None) -> str:
    """The output of ``AuditCheck.lean`` for a theorem with these axioms.

    Args:
        *axioms: The axioms' names.
        module: The module that declares each of them.
        command: The command of ``lean_audit.check_command`` it answers. Its
            first module is reported as the statement's, as it is wherever
            the audit loads a statement module.
    """
    report = {
        'status': lean_audit.CHECKED,
        'axioms': [{
            'name': name,
            'module': module
        } for name in axioms]
    }
    if command is not None:
        report[lean_audit.STATEMENT_MODULE] = statement_module(command)
    return lean_audit.REPORT_PREFIX + json.dumps(report)


def statement_module(command: Sequence[str]) -> str:
    """The first module that a command of ``lean_audit.check_command``
    loads."""
    rest = list(command)[list(command).index(str(lean_audit.CHECK_PROGRAM)) +
                         1:]
    if rest[0] == lean_audit.CLAIM_FLAG:
        rest = rest[1:]
    return rest[2]


def proves_calibration(command: Sequence[str]) -> bool:
    """Whether a fake Lean proves the theorem a check names because it is a
    challenge's calibration: every one is proved but those whose name says
    ``unproved``."""
    theorem = checked_theorem(command)
    return '.Calibration.' in theorem and 'unproved' not in theorem


def checked_theorem(command: Sequence[str]) -> str:
    """The theorem that a command of ``lean_audit.check_command`` checks."""
    rest = list(command)[list(command).index(str(lean_audit.CHECK_PROGRAM)) +
                         1:]
    return rest[1] if rest[0] == lean_audit.CLAIM_FLAG else rest[0]


@fake_lean.one_by_one
def lean_from_proved_file(command, cwd):
    """A Lean runner that reports as proved the theorems in ``proved.txt``.

    Builds always succeed. A target's theorem counts as proved if its name
    is a line of ``proved.txt`` in the root, so a test (or a scripted
    agent) breaks or repairs a proof by editing that file.
    """
    if list(command[:2]) == ['lake', 'build']:
        return 0, ''
    proved_file = cwd / PROVED_FILE
    proved = proved_file.read_text().split() if proved_file.is_file() else []
    if checked_theorem(command) in proved or proves_calibration(command):
        return 0, checked_output(command=command)
    return 0, checked_output('sorryAx', module='Init.Prelude', command=command)


def git(root: pathlib.Path, *args: str) -> str:
    """Runs git with a fixed identity and returns its standard output."""
    code, output = git_runner(['git', *args], root)
    if code != 0:
        raise AssertionError(output)
    return output.strip()


def git_runner(argv, cwd, env=None):
    """A delivery runner for tests: real git with a fixed identity.

    ``git push`` and ``gh`` are not run; they succeed, and ``gh pr create``
    answers with a fake URL. A command run in the launcher's own environment
    (``env`` None) does not inherit git identity variables, so that the
    identity stays ``Test`` even when the suite runs inside a bot run. An
    explicit environment, such as a bot environment, is used unchanged.
    """
    argv = list(argv)
    if argv[:2] == ['git', 'push']:
        return 0, ''
    if argv[0] == 'gh':
        if argv[1:3] == ['pr', 'create']:
            return 0, 'https://github.com/o/r/pull/9\n'
        return 0, ''
    if argv[0] == 'git':
        # By its full path: the PATH of a bot environment need not have git.
        argv = [
            shutil.which('git') or 'git', '-c', 'user.name=Test', '-c',
            'user.email=test@example.com', '-c', 'commit.gpgsign=false',
            *argv[1:]
        ]
    return delivery.run_subprocess(
        argv, cwd,
        git_fixture.environment() if env is None else env)


def init_git(root: pathlib.Path) -> None:
    """Makes the repository a git work tree with one commit on main."""
    # As the repository's: runs/ at the root only, so that the published
    # files of runs in results/<id>/runs/ are not ignored.
    (root / '.gitignore').write_text('/runs/\nnotes/\n')
    git(root, 'init', '-q', '-b', 'main')
    git(root, 'add', '-A')
    git(root, 'commit', '-q', '-m', 'base')


def bot_environ(test: unittest.TestCase) -> dict[str, str]:
    """Sets up the bot ``BOT`` outside the repository for one test.

    GitHub is not asked for a token: ``github_app.installation_token`` is
    replaced for the test.

    Returns:
        ``ENVIRON`` with the bot directory. ``HOME`` and ``PATH`` point to
        empty places, so that the watch on the owner's credentials sees no
        git configuration and no gh, the same before and after every run.
    """
    # pylint: disable-next=consider-using-with
    outside = tempfile.TemporaryDirectory()
    test.addCleanup(outside.cleanup)
    base = pathlib.Path(outside.name)
    github_app.save_config(base / 'bot', BOT)
    github_app.save_key(base / 'bot', 'not a real key')
    patcher = mock.patch.object(github_app,
                                'installation_token',
                                return_value={'token': 'not a real token'})
    patcher.start()
    test.addCleanup(patcher.stop)
    return {
        **ENVIRON, github_app.BOT_DIR_ENV: str(base / 'bot'),
        'HOME': str(base / 'home'),
        'PATH': str(base / 'no-bin')
    }


class RecordingRunner:
    """``git_runner`` that records each command with its environment.

    Attributes:
        calls: ``(argv, env)`` of every command, in order.
        open_pull_request: What ``gh pr list`` reports as the branch's open
            pull request, or None.
    """

    def __init__(self, open_pull_request: dict | None = None):
        self.calls: list[tuple[list[str], dict | None]] = []
        self.open_pull_request = open_pull_request

    def __call__(self, argv, cwd, env=None):
        self.calls.append((list(argv), None if env is None else dict(env)))
        if list(argv[:3]) == ['gh', 'pr', 'list'] and self.open_pull_request:
            return 0, json.dumps(self.open_pull_request)
        return git_runner(argv, cwd, env)

    def remote_calls(self) -> list[tuple[list[str], dict | None]]:
        """Returns the calls that reach GitHub: git push and gh."""
        return [(argv, env)
                for argv, env in self.calls
                if argv[:2] == ['git', 'push'] or argv[0] == 'gh']


def report_as_claude_code(root: pathlib.Path) -> None:
    """Gives the fake backend Claude Code's report format.

    With ``reporting``, a run then records its model and the version of its
    backend, which the gate asks of every new entry of a record of runs.
    """
    table_file = root / 'agents' / 'backends.json'
    table = json.loads(table_file.read_text())
    table['backends']['fake']['report'] = 'claude-stream-json'
    table_file.write_text(json.dumps(table))


def reporting(agent, model='claude-fable-5-2'):
    """Wraps a scripted agent so that its runs report like Claude Code's."""

    def executor(argv, cwd, env, stdin):
        code = agent(argv, cwd, env, stdin)
        if env.get(run_record.REPORT_ENV):
            events = [{
                'type': 'system',
                'subtype': 'init',
                'model': model,
                'claude_code_version': '2.1.332',
                'plugins': [],
                'mcp_servers': []
            }, {
                'type': 'result',
                'result': 'Done.',
                'modelUsage': {
                    model: {
                        'inputTokens': 3,
                        'outputTokens': 4
                    }
                }
            }]
            (cwd / env['LOOPGT_RUN_DIR'] / run_record.EVENTS_NAME).write_text(
                ''.join(json.dumps(event) + '\n' for event in events))
        return code

    return executor
