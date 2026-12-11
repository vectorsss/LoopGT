"""Command line interface: ``python -m loopgt <command>``.

Commands:

    domains                 List the domain packs.
    freeze check [--ref R]  Exit 1 if a frozen file changed.
    freeze lock             HUMAN ONLY. Record the frozen files' hashes.
    audit <domain>          Audit the domain's Lean targets (L1 / L3).
    verify <file>...        Re-check certificate files (L4).
    selftest <domain>       Run a domain's checkers on its fixtures.
    status [--write]        Validate and list the result ledger; --write
                            regenerates its index, results/README.md.
    site --out <dir>        Write the public site, generated from the records
                            and their git history (docs/method.md).
    new-domain <name>       Create a draft domain pack from the templates.
                            Add --checkers for certificate checkers.
    new-claim <domain> <claim>  Create a draft claim with its own proof
                            module (docs/domain_packs.md).
    new-challenge <domain> <question>  Create a draft challenge of an open
                            question, with an empty calibration.
    new-solution <question> ...  Create a solution of a sealed challenge.
    certificate-proof <claim>  Write the proof of a solution from the data
                            of its certificate (docs/domain_packs.md).
    backends                List the agent backends and the active settings.
    run --role <role> ...   Start a role with a coding agent (docs/agents.md).
    levels                  Show the review level of every unit, and why a
                            seal is stale.
    seal <unit> ...         Seal a unit after an agent review (no human).
    unseal <unit>           HUMAN ONLY. Remove a seal; names the seals it
                            leaves stale, and the files of it they import.
    attest <d>@<q> --review <run> [--again]  HUMAN ONLY. Record the
                            calibration of a sealed challenge, beside its
                            seal; --again records the bytes of a revoked
                            record again.
    revoke <key> --reason <text>   HUMAN ONLY. Withdraw a record of evidence;
                            names the seals it leaves stale.
    auto-setup <domain> ... Model, review and seal a Setup unattended.
    auto-solve <question>   Solvers on a sealed, calibrated challenge; each
                            verified bound a solution's pull request. With
                            --informal, Informal Provers: each proof in
                            natural language that agents accept is the
                            pull request of an informal result.
    auto-batch <question>...  A batch of questions, one after another,
                            under one cap: auto-solve on each, and with
                            --seal the merged solutions sealed.
    auto-writeup <domain> <name>  A paper about results that machines
                            checked: a writer writes the LaTeX, a verifier
                            reads each theorem against its Lean statement,
                            and the PDF is built on a branch of its own.
    build-writeup <name>    Build a paper again from its source and the
                            records. No agent runs.
    auto-research <domain>  Unattended rounds of the research loop, or with
                            --survey, a survey of the open questions.
    blind-review <claim>    A second review of a claim by a Reviewer who does
                            not see the earlier ones. Records nothing.
    informal-selftest <domain>  Test the checks of an informal proof on
                            drafts whose answer is known. Delivers nothing.
    scout <domain> --questions <file>  The sources of a new paper on open
                            questions, in notes/sources/<domain>/, and the
                            auto-paper command that starts it.
    calibrate [<domain>...] Prove the open calibration targets unattended.
    seal-claim <result>     Seal an approved claim after its merge.
    redeliver [<branch>]    Rebase an agent branch onto main, audit it and
                            force-push it with a lease (--bot: as the bot).
    bot create|install|status   Set up the bot identity (docs/agents.md).
    bot token|credential        Used by bot runs; not for interactive use.

Every command exits 0 on success and non-zero otherwise, so the commands can
be used directly in CI and in agent instructions. Exit code 3 means a run
was voided; 4 means that an ``auto-research`` round was interrupted, or waits
for its review, and can be continued.

The commands are grouped by module: ``repository`` (checks, ledger, site,
scaffolds and review levels), ``run`` (``backends`` and ``run``),
``pipelines`` (the unattended commands), ``informal`` (those on informal
results) and ``bot``; ``common`` holds what they share.
"""

import argparse
from collections.abc import Mapping, MutableMapping, Sequence
import os
import pathlib
import sys

from loopgt.bot import github_app
from loopgt.cli import bot
from loopgt.cli import pipelines
from loopgt.cli import repository
from loopgt.cli import run
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import profiles
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import unit_runs
from loopgt.website import build as site_build
from loopgt.website import corpus as site_corpus
from loopgt.website import gitlog as site_gitlog


def _build_parser(
) -> tuple[argparse.ArgumentParser, Mapping[str, argparse.ArgumentParser]]:
    """Returns the parser and the parser of each command."""
    parser = argparse.ArgumentParser(
        prog='loopgt',
        description='LoopGT verification and bookkeeping commands.')
    commands = parser.add_subparsers(dest='command', required=True)
    repository.add_commands(commands)
    run.add_commands(commands)
    pipelines.add_commands(commands)
    bot.add_commands(commands)
    return parser, commands.choices


def _flag(flag: str, value: object) -> str:
    """A flag with the value that a profile gives it, as the command line
    would have it."""
    name = flag.replace('_', '-')
    if isinstance(value, bool):
        return f'--{name}' if value else f'--no-{name}'
    return f'--{name} {value}'


def with_profile(argv: Sequence[str], args: argparse.Namespace,
                 root: pathlib.Path,
                 environ: MutableMapping[str, str]) -> argparse.Namespace:
    """Applies the profile of a command that starts agents unattended
    (``profiles``): its options become the defaults of the command's flags,
    and the settings it adds go into ``environ``.

    Args:
        argv: The arguments of the command, as parsed.
        args: What they parsed to. The profile is the one of
            ``--profile``, else of ``LOOPGT_PROFILE``, else the default of
            ``agents/profiles.json``.
        root: Repository root.
        environ: The environment, which the profile's settings join.

    Returns:
        The arguments parsed again with the profile's defaults, or ``args``
        if the command takes no profile or none is named.

    Raises:
        profiles.ProfileError: If the profile is unknown or not well formed.
    """
    if not hasattr(args, 'profile'):
        return args
    name = (args.profile or environ.get(profiles.ENV_NAME, '').strip() or
            profiles.default(root))
    if not name:
        return args
    roles = set(runner.list_roles(root))
    profile = profiles.find(root, name, roles)
    parser, commands = _build_parser()
    options = profiles.defaults(
        profile, lambda flag: hasattr(args, flag), lambda flag: any(word in (
            f'--{flag.replace("_", "-")}', f'--no-{flag.replace("_", "-")}'
        ) or word.startswith(f'--{flag.replace("_", "-")}=') for word in argv))
    commands[args.command].set_defaults(**options)
    parsed = parser.parse_args(argv)
    added = profiles.environment(profile, environ, roles)
    environ.update(added)
    shown = [_flag(flag, value) for flag, value in options.items()
            ] + [f'{key}={value}' for key, value in sorted(added.items())]
    if shown:
        print(f'profile {name}: ' + '; '.join(shown) +
              ' (what the command line gives or the environment sets stays)',
              file=sys.stderr)
    return parsed


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface.

    Args:
        argv: Arguments without the program name. Defaults to ``sys.argv``.

    Returns:
        The process exit code.
    """
    argv = list(sys.argv[1:] if argv is None else argv)
    split = argv.index('--') if '--' in argv else len(argv)
    args = _build_parser()[0].parse_args(argv[:split])
    try:
        root = paths.find_root()
        args = with_profile(argv[:split], args, root, os.environ)
        args.agent_args = argv[split + 1:]
        return args.run(args, root)
    except (domains.DomainError, backends.BackendError, FileNotFoundError,
            run_record.RunRefusedError, run_record.AgentNotFoundError,
            seal.SealError, pipeline.PipelineError, delivery.DeliveryError,
            github_app.BotError, site_build.BuildError, site_corpus.CorpusError,
            site_gitlog.GitError, unit_runs.RunsError) as error:
        print(f'error: {error}')
        return 2
