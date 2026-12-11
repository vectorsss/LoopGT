"""The commands on the repository itself: the domain packs, the frozen
files, the audits and checks, the ledger, the site, the scaffolds, the
review levels, and the seals and their records.

``seal``, ``unseal``, ``attest`` and ``revoke`` change
``sealed.lock``. The owner runs them, or a pipeline in its own process,
never an agent (``AGENTS.md``, rule 1). ``unseal`` and ``revoke`` name the
seals that the change leaves stale, those that ``seal.stale`` finds fresh
before it and stale after it, and the order of the stages that lower their
results before the change, so that every stage passes the gate
(``docs/review_modes.md``, "Stale seals"). ``unseal`` names the files of the
unit that each of them imports: a change that seals the unit again with
those bytes leaves them fresh, and lowers nothing. ``seal`` says whether
the new seal is stale from the start. ``seal`` and ``attest`` read the
review run on this machine, then record and publish it in the unit's
directory, as the pipelines do: the gate, the ledger and the site read a
run there alone, so either command exits 1 when the run is not published
there, and ``attest`` when the record does not count. ``attest --again``
records again the bytes of a record that a revoke withdrew, which the core
refuses otherwise. ``status`` and ``levels`` refuse a ``sealed.lock`` that
does not parse, with which no level and no stale seal would be right.
"""

import argparse
import dataclasses
import json
import pathlib
import sys

from loopgt.cli import common
from loopgt.core import attestations
from loopgt.core import certificates
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import lean_certificates
from loopgt.records import ledger
from loopgt.records import scaffold
from loopgt.records import sources
from loopgt.records import paper_runs
from loopgt.records import unit_runs
from loopgt.records import writeups
from loopgt.website import build as site_build
from loopgt.website import corpus as site_corpus
from loopgt.website import gitlog as site_gitlog
from loopgt.website import links as site_links


def _cmd_domains(args: argparse.Namespace, root: pathlib.Path) -> int:
    del args  # Unused.
    for name in domains.list_names(root):
        domain = domains.load(root, name)
        print(f'{name}\t{domain.title}')
    return 0


def _cmd_freeze(args: argparse.Namespace, root: pathlib.Path) -> int:
    if args.action == 'lock':
        print(f'locked {freeze.lock(root)} files')
        return 0
    problems = freeze.check(root)
    if args.ref:
        problems += freeze.check_against_ref(root, args.ref)
    return common.print_problems(problems, 'frozen files OK')


def _cmd_audit(args: argparse.Namespace, root: pathlib.Path) -> int:
    domain = domains.load(root, args.domain)
    try:
        results = lean_audit.audit(root, domain, only=args.only, jobs=args.jobs)
    except lean_audit.FrozenFilesChangedError as error:
        print(error)
        print('ABORT: frozen files changed or not locked')
        return 1
    except lean_audit.LeanNotFoundError as error:
        print(f'ABORT: {error}')
        return 2
    units = {target.unit for target in domain.targets}
    levels = {unit: seal.level(root, unit) for unit in sorted(units)}
    print(
        json.dumps(
            {
                'domain': domain.name,
                'review_levels': levels,
                'targets': [dataclasses.asdict(r) for r in results],
            },
            indent=2))
    drafts = [unit for unit, level in levels.items() if level == seal.DRAFT]
    if drafts:
        print('WARNING: these units are drafts, so their statements can still '
              'change and their proofs do not count yet: ' + ', '.join(drafts),
              file=sys.stderr)
    return 0 if lean_audit.all_proved(results) else 1


def _cmd_verify(args: argparse.Namespace, root: pathlib.Path) -> int:
    problems = freeze.check(root)
    if problems:
        common.print_problems(problems, '')
        print('ABORT: frozen files changed or not locked')
        return 1
    all_valid = True
    for name in args.files:
        verdict = certificates.verify_file(root, pathlib.Path(name))
        print(json.dumps(dataclasses.asdict(verdict)))
        all_valid = all_valid and verdict.valid
    return 0 if all_valid else 1


def _cmd_selftest(args: argparse.Namespace, root: pathlib.Path) -> int:
    domain = domains.load(root, args.domain)
    return common.print_problems(
        certificates.selftest(root, domain),
        f'{domain.name}: checkers pass their fixtures')


def _lock_error(root: pathlib.Path) -> str | None:
    """Says why ``sealed.lock`` cannot be read, and how to repair it; None
    if it can. Every level, and every stale seal, is read with it, so no
    command that reports them reports anything then."""
    try:
        freeze.read_lock(root)
    except ValueError as error:
        return (f'error: {error}. Repair it: `python -m loopgt freeze check` '
                'reports it too')
    return None


def _cmd_status(args: argparse.Namespace, root: pathlib.Path) -> int:
    error = _lock_error(root)
    if error:
        print(error)
        return 2
    results, problems = ledger.load_all(root)
    for result in results:
        problems.extend(ledger.validate(root, result))
    problems.extend(
        sources.model_problems(root, [
            name for name in domains.list_names(root)
            if seal.level(root, name) == seal.DRAFT
        ]))
    problems.extend(unit_runs.record_problems(root))
    problems.extend(paper_runs.tree_problems(root))
    problems.extend(writeups.problems(root))
    print(ledger.render_table(root, results))
    stale = [
        (result, reason)
        for result in results
        for reason in ledger.result_stale(root, result.domain, result.result_id)
    ]
    if stale:
        print('Stale: what these results rest on is no longer what their '
              'seals recorded, so their specification counts as a draft '
              '(docs/review_modes.md, "Stale seals"):')
        for result, reason in stale:
            print(f'  {result.result_id} ({result.status}): {reason}')
    for line in informal.report(root, results):
        print(line)
    if args.write:
        ledger.write_index(root, results)
        print(f'wrote {ledger.INDEX_PATH}')
    return common.print_problems(problems,
                                 f'{len(results)} result(s), ledger OK')


def _cmd_site(args: argparse.Namespace, root: pathlib.Path) -> int:
    with site_gitlog.Repository(root) as repository:
        if repository.is_shallow():
            print('error: the history is cut off, so the dates would be wrong. '
                  'Fetch all of it: git fetch --unshallow')
            return 2
    corpus = site_corpus.load(root)
    out = pathlib.Path(args.out)
    number = site_build.write(corpus, out)
    for line in site_build.report(corpus):
        print(line)
    if corpus.is_changed:
        print('WARNING: the work tree has changes, so this is not the site of '
              f'commit {corpus.head.hash[:12]}')
    return common.print_problems(site_links.broken(out),
                                 f'wrote {number} files')


def _cmd_new_domain(args: argparse.Namespace, root: pathlib.Path) -> int:
    for path in scaffold.new_domain(root, args.name, args.checkers):
        print(f'wrote {path.relative_to(root)}')
    print('Draft created. Next: write the Setup, have a human review it '
          '(setup_review.md), then add the spec files to FROZEN.')
    return 0


def _cmd_new_claim(args: argparse.Namespace, root: pathlib.Path) -> int:
    for path in scaffold.new_claim(root, args.domain, args.claim):
        print(f'wrote {path.relative_to(root)}')
    print('Draft created. Next: write the definitions and the statement, '
          'then the proof in Proof.lean and other files of its folder.')
    return 0


def _cmd_new_challenge(args: argparse.Namespace, root: pathlib.Path) -> int:
    for path in scaffold.new_challenge(root, args.domain, args.question,
                                       args.kind, args.type, args.certificate):
        print(f'wrote {path.relative_to(root)}')
    print('Draft created. Next: cite each baseline with a link in the JSON '
          'file, state the challenge in the Lean file from the Setup, list '
          'the targets of its calibration in calibration.json and state them '
          'in Calibration.lean (docs/domain_packs.md, "Challenges").' +
          (' Then define Data and check in Certificate.lean, list the keys of '
           'its JSON objects in certificate.json, and prove check_sound.'
           if args.certificate else ''))
    return 0


def _cmd_new_solution(args: argparse.Namespace, root: pathlib.Path) -> int:
    side = args.side or ('proof' if args.proves else 'refutation')
    written = scaffold.new_solution(root, args.question, side, args.value,
                                    args.agent, args.model, args.certificate,
                                    args.assuming)
    for path in written:
        print(f'wrote {path.relative_to(root)}')
    if written[-2].name == lean_certificates.DATA_FILE:
        task = ('give the data of the instance in '
                f'{written[-2].relative_to(root)}, then write the proof from '
                'it with `python -m loopgt certificate-proof '
                f'{written[-2].parent.name}`')
    elif args.certificate:
        task = ('add the instance to the certificate\'s data, and check it '
                'with `python -m loopgt verify`')
    else:
        task = 'prove it in Proof.lean and other files of its folder'
    print(f'Draft created. Next: {task}; change no other file it wrote '
          '(agents/roles/solver.md).')
    return 0


def _cmd_new_informal(args: argparse.Namespace, root: pathlib.Path) -> int:
    side = args.side or ('proof' if args.proves else 'refutation')
    written = scaffold.new_informal(root, args.question, side, args.value)
    for path in written:
        print(f'wrote {path.relative_to(root)}')
    results, _ = ledger.load_all(root)
    found = informal.parse(
        next(r for r in results if r.result_id == written[0].parent.name))[0]
    against = informal_new.conflict(
        root, [r for r in results if r.result_id != found.result_id],
        found.domain, found.question, found.side, found.value)
    if against:
        print('Note: it cannot hold together with the informal result '
              f'{against}. If its review approves it, the two are in '
              'conflict, and neither stands.')
    print(f'Draft created. Next: write the proof in '
          f'{written[-1].relative_to(root)}, as a blueprint; change no other '
          'file it wrote (docs/review_modes.md, "Informal results"). List '
          f'what the result cites in {sources.FILE_NAME} beside it '
          '(docs/source_records.md).')
    return 0


def _cmd_certificate_proof(args: argparse.Namespace, root: pathlib.Path) -> int:
    try:
        path = lean_certificates.write_proof(root, args.claim)
    except lean_certificates.CertificateError as error:
        print(f'error: {error}')
        return 2
    print(f'wrote {path.relative_to(root)}')
    solution = solutions.find(root, args.claim)
    print('Next: `python -m loopgt audit '
          f'{solution.domain} --only '
          f'{solutions.namespace(solution.domain, solution.claim)}.'
          f'{solutions.THEOREM}` until it reports proved.')
    return 0


def _stale_note(reasons: list[str]) -> str:
    """Returns the note of a line of ``levels`` that says why it is stale."""
    return f'\t(stale: {"; ".join(reasons)})' if reasons else ''


def _claim_level(root: pathlib.Path, domain: str, claim: str) -> str:
    """Returns the line of ``levels`` for a claim: its result's level.

    That is the level the ledger and the site show (``seal.result_level``).
    If a unit it counts is stale, the line says why; otherwise, if the level
    is below the claim's own level, it names what lowers it.
    """
    found = seal.statement_levels(root, domain, claim)
    lowest = min(found.values(), key=seal.LEVELS.index)
    reasons = ledger.result_stale(root, domain, claim)
    if reasons:
        return lowest + _stale_note(reasons)
    own = found[f'{domain}:{claim}']
    if lowest == own:
        return lowest
    below = [name for name, value in found.items() if value == lowest]
    return f'{lowest}\t(the claim itself: {own}; {lowest}: {", ".join(below)})'


def _unit_level(root: pathlib.Path, unit: str) -> str:
    """Returns the line of ``levels`` for a Setup or a challenge: its level,
    and why it is stale if it is."""
    return seal.level(root, unit) + _stale_note(ledger.stale(root, unit))


def _cmd_levels(args: argparse.Namespace, root: pathlib.Path) -> int:
    del args  # Unused.
    error = _lock_error(root)
    if error:
        print(error)
        return 2
    for name in domains.list_names(root):
        print(f'{name}\t{_unit_level(root, name)}')
        pack_dir = root / paths.DOMAINS_DIR / name
        for claim in domains.claim_ids(pack_dir):
            print(f'{name}:{claim}\t{_claim_level(root, name, claim)}')
        for question in challenges.ids(pack_dir):
            unit = f'{name}@{question}'
            print(f'{unit}\t{_unit_level(root, unit)}')
    return 0


def _publish_review(root: pathlib.Path, unit: str, run_id: str) -> bool:
    """Records and publishes the review run that a seal or a record rests
    on, in the unit's directory (``unit_runs.record_runs``), and says what to
    commit with ``sealed.lock``.

    Returns:
        Whether the run is published there now, as the gate, the ledger and
        the site read it (``attestations.published_reader``).
    """
    unit_dir = attestations.unit_home(unit)
    try:
        added = unit_runs.record_runs(root, unit_dir, [(run_id, None)])
    except (unit_runs.RunsError, OSError) as error:
        if attestations.published_reader(root, unit)(run_id) is not None:
            print(f'error: {unit_dir}/{unit_runs.FILE_NAME} cannot be read: '
                  f'{error}. Review run {run_id} is published in '
                  f'{unit_dir}/runs/ already, so what rests on it counts, but '
                  'the gate refuses a record of runs that it cannot read: '
                  'repair the record before you commit.')
            return True
        print(f'error: review run {run_id} is not published in {unit_dir}: '
              f'{error}. The gate, the ledger and the site read a review run '
              'there alone, so until it is published the gate refuses what '
              f'rests on it in {freeze.SEAL_NAME}, and a record that rests on '
              'it does not count. Repair the record of runs, then publish the '
              f'run: python -m loopgt record-runs {unit} {run_id}')
        return False
    if added:
        print(f'published review run {run_id} in {unit_dir}/runs/ and '
              f'{unit_dir}/{unit_runs.FILE_NAME}: commit them with '
              f'{freeze.SEAL_NAME}')
    return True


def _cmd_seal(args: argparse.Namespace, root: pathlib.Path) -> int:
    entry = seal.seal(root,
                      args.unit,
                      args.review_run,
                      skip_build=args.skip_build)
    print(json.dumps(entry, indent=2))
    print(f'sealed {args.unit} at review level "{seal.AGENT}": no human has '
          'compared it with its source')
    reasons = ledger.stale(root, args.unit)
    if reasons:
        print('It is stale from the start, so the results that rest on it '
              'count as drafts until what it rests on is sealed or frozen '
              'with the bytes that its seal records (docs/review_modes.md, '
              f'"Stale seals"): {"; ".join(reasons)}')
    published = _publish_review(root, args.unit, args.review_run)
    if entry['kind'] == seal.CHALLENGE:
        key = attestations.key(args.unit, attestations.CALIBRATION,
                               entry['sealed_at'])
        record = freeze.read_lock(root).attestations.get(key) or {}
        reason = seal.uncalibrated(root, args.unit)
        if (record.get('origin') == attestations.SEAL and
                record.get('review') == entry['review']):
            print(f'recorded its calibration as {key}' +
                  (f', which does not count: {reason}' if reason else ''))
        elif reason:
            print(f'it is not calibrated: {reason}')
        else:
            print('its calibration recorded before counts for it')
    return 0 if published else 1


def _result_status(root: pathlib.Path, unit: str) -> str | None:
    """Returns the status of the result of a claim; None for another unit
    or a claim without a result."""
    if attestations.unit_kind(unit) != seal.CLAIM:
        return None
    record = (root / paths.RESULTS_DIR / unit.partition(':')[2] /
              ledger.RECORD_NAME)
    try:
        status = json.loads(record.read_text(encoding='utf-8')).get('status')
    except (OSError, ValueError, AttributeError):
        return None
    return status if isinstance(status, str) else None


def _is_solution(root: pathlib.Path, unit: str) -> bool:
    """Whether a claim is a solution of a challenge, as the gate reads it."""
    if attestations.unit_kind(unit) != seal.CLAIM:
        return False
    domain, _, claim = unit.partition(':')
    try:
        return solutions.load(root, domain, claim) is not None
    except solutions.SolutionError:
        return True


def _seals(root: pathlib.Path) -> dict[str, dict]:
    """Returns the seals of ``sealed.lock``; none if it does not parse, which
    the command that changes it then reports."""
    try:
        return freeze.read_seals(root)
    except ValueError:
        return {}


def _fresh_seals(root: pathlib.Path) -> set[str]:
    """Returns the seals that are not stale now (``seal.stale``): before a
    change, those of which the change may leave some stale."""
    return {name for name in _seals(root) if not seal.stale(root, name)}


def _describe(root: pathlib.Path, name: str) -> str:
    """Names a seal, and the status of its result if it has one."""
    status = _result_status(root, name)
    kind = 'a solution; ' if _is_solution(root, name) else ''
    return name + (f' ({kind}its result: {status})' if status else '')


def _lowering(root: pathlib.Path, names: list[str], which: str) -> str:
    """Returns the steps that lower the results of seals that a change
    leaves stale, before it, so that every stage passes the gate
    (``docs/review_modes.md``, "Stale seals"); '' if no result of theirs has
    a status that the ledger checks.

    Args:
        root: Repository root.
        names: The seals.
        which: Which of their results a step lowers, after "the status of".
    """
    checked = [
        name for name in names
        if _result_status(root, name) in ledger.CHECKED_STATUSES
    ]
    if not checked:
        return ''
    solved = [name for name in checked if _is_solution(root, name)]
    groups = [('solutions', solved),
              ('other results',
               [name for name in checked if name not in solved])]
    steps = [
        f'set the status of {which.format(what=what, names=", ".join(names))} '
        'to "candidate", then `python -m loopgt status --write`;'
        for what, names in groups
        if names
    ]
    steps.append('this change. Keep it out of the trees of the steps before: '
                 f'undo it (`git checkout -- {freeze.SEAL_NAME}`), and run '
                 'this command again after them.')
    return ('The ledger refuses "verified", "approved" and "accepted" on a '
            'stale specification, and the gate checks every stage on its own '
            'tree, so the results are lowered before the change, each step in '
            'a stage or a pull request of its own, in this order '
            '(docs/review_modes.md, "Stale seals"):\n' + '\n'.join(
                f'  {number}. {step}' for number, step in enumerate(steps, 1)))


def _cmd_unseal(args: argparse.Namespace, root: pathlib.Path) -> int:
    fresh = _fresh_seals(root)
    files = set(_seals(root).get(args.unit, {}).get('files', {}))
    dependents = seal.unseal(root, args.unit)
    print(f'unsealed {args.unit}. Audit again every proof that relied on it. '
          'Its records of evidence stay; one about content that changes '
          'stops counting.')
    stale = sorted(name for name in fresh if seal.stale(root, name))
    kept = [name for name in dependents if name in fresh and name not in stale]
    if kept:
        print('These rest on it but stay fresh, as what they import is frozen: '
              f'{", ".join(kept)}.')
    if not stale:
        return 0
    units = _seals(root)
    print(f'Stale now, until {args.unit} is sealed or frozen again with the '
          'bytes they import:')
    for name in stale:
        imported = sorted(files & set(units[name].get('imports') or {}))
        print(f'  {_describe(root, name)}' +
              (f': it imports {", ".join(imported)}' if imported else ''))
    steps = _lowering(
        root, stale, 'each of the {what} ({names}) that imports a file that '
        'this change alters')
    if not steps:
        print('No result of theirs has a status that the ledger checks on a '
              'stale specification, so this change can be committed as it is.')
        return 0
    print(f'Seal or freeze {args.unit} again in this change, with the files '
          'they import as they are, a challenge with its build, and they stay '
          'fresh: nothing is lowered. A change that alters one of those files '
          'leaves the seals that import it stale. ' + steps)
    return 0


def _cmd_attest(args: argparse.Namespace, root: pathlib.Path) -> int:
    # The core records the bytes of a revoked record again only when the
    # owner asks for it: ``--again`` passes ``again``, and nothing else does.
    key, record = seal.attest(root, args.unit, args.review_run,
                              **({
                                  'again': True
                              } if args.again else {}))
    print(json.dumps({key: record}, indent=2))
    _publish_review(root, args.unit, args.review_run)
    reason = seal.uncalibrated(root, args.unit)
    if reason:
        print(f'recorded the calibration of {args.unit} as {key}, which does '
              f'not count: {reason}')
        return 1
    print(f'recorded the calibration of {args.unit} as {key}. Its seal did '
          'not change, so what imports it keeps its level.')
    return 0


def _cmd_revoke(args: argparse.Namespace, root: pathlib.Path) -> int:
    fresh = _fresh_seals(root)
    key = seal.revoke(root, args.key, args.reason)
    found = freeze.read_lock(root)
    unit = str(found.attestations[key]['unit'])
    print(f'recorded {key}: {args.key} no longer counts.')
    reason = (seal.uncalibrated(root, unit)
              if attestations.unit_kind(unit) == seal.CHALLENGE else None)
    if reason:
        print(f'{unit} is not calibrated now ({reason}): no solution of it '
              'is sealed until a new calibration of it is recorded. The owner '
              'records one by hand, on a new review of its calibration alone: '
              f'`python -m loopgt attest {unit} --review <run>`, with '
              '`--again` if its material is still what the revoke withdrew '
              '(docs/review_modes.md, "What `attest` requires").')
    stale = sorted(name for name in fresh if seal.stale(root, name))
    if not stale:
        return 0
    print('Stale now, as what they rely on no longer counts:')
    for name in stale:
        print(f'  {_describe(root, name)}: {ledger.stale(root, name)[0]}')
    steps = _lowering(root, stale, 'the {what} ({names})')
    print(steps or 'No result of theirs has a status that the ledger checks '
          'on a stale specification, so this change can be committed as it '
          'is.')
    return 0


def _add_challenge_commands(commands) -> None:
    """Adds the scaffolds of challenges and of their solutions."""
    challenge_parser = commands.add_parser(
        'new-challenge', help='scaffold a challenge of an open question')
    challenge_parser.add_argument('domain')
    challenge_parser.add_argument('question', help='the question\'s id')
    challenge_parser.add_argument('--kind',
                                  choices=challenges.KINDS,
                                  default=challenges.BOUND)
    challenge_parser.add_argument(
        '--type',
        choices=challenges.VALUE_TYPES,
        default=challenges.VALUE_TYPES[0],
        help='for a bound: the type of a solution\'s value (default: '
        f'{challenges.VALUE_TYPES[0]})')
    challenge_parser.add_argument(
        '--certificate',
        metavar='DIRECTION',
        choices=solutions.SIDES,
        help='also scaffold a certificate module, whose solutions of this '
        'direction give the data of an instance: lower or upper for a bound, '
        'proof or refutation for a conjecture')
    challenge_parser.set_defaults(run=_cmd_new_challenge)

    solution_parser = commands.add_parser(
        'new-solution', help='scaffold a solution of a sealed challenge')
    solution_parser.add_argument('question', help='the question\'s id')
    kind = solution_parser.add_mutually_exclusive_group(required=True)
    kind.add_argument('--side',
                      choices=challenges.SIDES,
                      help='a side of a bound; needs --value')
    kind.add_argument('--proves',
                      action='store_true',
                      help='a proof of a conjecture')
    kind.add_argument('--refutes',
                      action='store_true',
                      help='a refutation of a conjecture')
    solution_parser.add_argument('--value',
                                 help='the value of a side, such as 17/12')
    solution_parser.add_argument(
        '--certificate',
        action='store_true',
        help='give a certificate instead of a proof: the data of an instance '
        'that the challenge\'s certificate module checks in Lean (trust level '
        'L1), or else a certificate that a checker decides, on a side that '
        'takes one (L4)')
    solution_parser.add_argument(
        '--assuming',
        metavar='QUESTION',
        help='a reduction: assume the conjecture challenge of this question, '
        'which is drafted if it has none')
    solution_parser.add_argument('--agent',
                                 default='',
                                 help='the agent you declare, for the site')
    solution_parser.add_argument('--model',
                                 default='',
                                 help='the model you declare, for the site')
    solution_parser.set_defaults(run=_cmd_new_solution)

    informal_parser = commands.add_parser(
        'new-informal',
        help='scaffold an informal result: a proof in natural language of '
        'what a sealed, calibrated challenge asks, which Lean does not check')
    informal_parser.add_argument('question', help='the question\'s id')
    kind = informal_parser.add_mutually_exclusive_group(required=True)
    kind.add_argument('--side',
                      choices=challenges.SIDES,
                      help='a side of a bound; needs --value')
    kind.add_argument('--proves',
                      action='store_true',
                      help='a proof of a conjecture')
    kind.add_argument('--refutes',
                      action='store_true',
                      help='a refutation of a conjecture')
    informal_parser.add_argument('--value',
                                 help='the value of a side, such as 17/12')
    informal_parser.set_defaults(run=_cmd_new_informal)

    proof_parser = commands.add_parser(
        'certificate-proof',
        help='write the proof of a solution from the data of its certificate')
    proof_parser.add_argument('claim', help='the solution\'s claim')
    proof_parser.set_defaults(run=_cmd_certificate_proof)


def add_commands(commands) -> None:
    """Adds the commands that check, list and scaffold the repository."""
    commands.add_parser('domains',
                        help='list domain packs').set_defaults(run=_cmd_domains)

    freeze_parser = commands.add_parser('freeze', help='frozen-file checks')
    freeze_parser.add_argument('action', choices=('check', 'lock'))
    freeze_parser.add_argument(
        '--ref',
        help='with check: also require FROZEN and frozen.lock to match this '
        'trusted git revision, for example origin/main, and its seals and '
        'records to be unchanged')
    freeze_parser.set_defaults(run=_cmd_freeze)

    audit_parser = commands.add_parser('audit', help='audit Lean targets')
    audit_parser.add_argument('domain')
    audit_parser.add_argument(
        '--only', help='audit only theorems whose name ends with this')
    audit_parser.add_argument(
        '--jobs',
        type=int,
        default=1,
        metavar='N',
        help='run up to N checks at the same time; the builds run one after '
        'the other (default: 1)')
    audit_parser.set_defaults(run=_cmd_audit)

    verify_parser = commands.add_parser('verify', help='re-check certificates')
    verify_parser.add_argument('files', nargs='+')
    verify_parser.set_defaults(run=_cmd_verify)

    selftest_parser = commands.add_parser(
        'selftest', help='run checkers on valid and forged fixtures')
    selftest_parser.add_argument('domain')
    selftest_parser.set_defaults(run=_cmd_selftest)

    status_parser = commands.add_parser('status', help='result ledger')
    status_parser.add_argument('--write',
                               action='store_true',
                               help='also write the index, results/README.md')
    status_parser.set_defaults(run=_cmd_status)

    site_parser = commands.add_parser('site', help='write the public site')
    site_parser.add_argument('--out',
                             required=True,
                             help='the directory; it must be empty or not '
                             'there')
    site_parser.set_defaults(run=_cmd_site)

    new_parser = commands.add_parser('new-domain', help='scaffold a domain')
    new_parser.add_argument('name')
    new_parser.add_argument(
        '--checkers',
        action='store_true',
        help='also scaffold checkers.py and fixtures/ (default: none)')
    new_parser.set_defaults(run=_cmd_new_domain)

    claim_parser = commands.add_parser(
        'new-claim', help='scaffold a claim and its proof module')
    claim_parser.add_argument('domain')
    claim_parser.add_argument('claim', help='snake_case; also the result id')
    claim_parser.set_defaults(run=_cmd_new_claim)

    _add_challenge_commands(commands)

    commands.add_parser('levels',
                        help='show review levels').set_defaults(run=_cmd_levels)

    seal_parser = commands.add_parser('seal',
                                      help='seal a unit after an agent review')
    seal_parser.add_argument(
        'unit', help='<domain>, <domain>:<claim> or <domain>@<question>')
    seal_parser.add_argument('--review-run',
                             required=True,
                             help='id of the completed review run')
    seal_parser.add_argument('--skip-build',
                             action='store_true',
                             help='do not require the Lean module to build')
    seal_parser.set_defaults(run=_cmd_seal)

    unseal_parser = commands.add_parser(
        'unseal', help='HUMAN ONLY: remove a seal; names the stale ones')
    unseal_parser.add_argument('unit')
    unseal_parser.set_defaults(run=_cmd_unseal)

    _add_record_commands(commands)


def _add_record_commands(commands) -> None:
    """Adds the owner's commands on the records of ``sealed.lock``."""
    attest_parser = commands.add_parser(
        'attest',
        help='HUMAN ONLY: record the calibration of a sealed challenge')
    attest_parser.add_argument('unit', help='<domain>@<question>')
    attest_parser.add_argument(
        '--review',
        dest='review_run',
        metavar='RUN',
        required=True,
        help='id of the completed run that reviewed the calibration')
    attest_parser.add_argument(
        '--again',
        action='store_true',
        help='record again, on purpose, the bytes of a record that a revoke '
        'withdrew, which is refused otherwise: a revoke lasts')
    attest_parser.set_defaults(run=_cmd_attest)

    revoke_parser = commands.add_parser(
        'revoke', help='HUMAN ONLY: withdraw a record of evidence')
    revoke_parser.add_argument('key', help='the key of the record')
    revoke_parser.add_argument('--reason',
                               required=True,
                               help='why, in a sentence')
    revoke_parser.set_defaults(run=_cmd_revoke)
