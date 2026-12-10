"""What a run is made of, as data: its options and its record.

A run's options (``RunOptions``) say how it starts; its record
(``RunRecord``) is what ``runs/<id>/run.json`` holds when it ends, with the
status ``completed``, ``failed`` or ``voided``. This module also names the
files of the run directory, the environment variables through which a run
tells the runs it starts how it was started, and the errors of a run that
cannot start or is stopped. ``runner`` starts the run.
"""

from collections.abc import Mapping
import dataclasses

from loopgt.launcher import agent_guard
from loopgt.launcher import agent_reports
from loopgt.launcher import backends

RECORD_NAME = 'run.json'

PROMPT_NAME = 'prompt.md'

OUTPUT_NAME = 'output.txt'

EVENTS_NAME = agent_reports.EVENTS_NAME

RUN_DIR_ENV = 'LOOPGT_RUN_DIR'

ROLE_ENV = 'LOOPGT_ROLE'

HEADLESS_ENV = 'LOOPGT_HEADLESS'

PERMISSION_ENV = 'LOOPGT_PERMISSION'

BOT_ENV = 'LOOPGT_BOT'

# Tells ``run_subprocess`` the report format of a headless run. It is removed
# before the agent starts, so the agent never sees it.
REPORT_ENV = 'LOOPGT_REPORT_FORMAT'

RUNNING = 'running'

COMPLETED = 'completed'

FAILED = 'failed'

VOIDED = 'voided'


class RunRefusedError(RuntimeError):
    """A precondition failed, so the agent was not started (see ``run``)."""


# The launcher stopped the agent (``agent_guard``).
AgentStoppedError = agent_guard.StoppedError


class AgentNotFoundError(RuntimeError):
    """The backend's executable is not installed, or cannot be executed."""


@dataclasses.dataclass(frozen=True)
class RunOptions:
    """How to run a role, independent of which backend runs it.

    Attributes:
        task: The task text appended to the role file and its procedure.
        headless: Run non-interactively.
        permission: Permission level, one of ``backends.PERMISSIONS``.
        extra_args: Arguments passed to the agent unchanged.
        allow_unlocked: Start even if ``freeze.check`` reports problems,
            for example before the first ``freeze lock``. The snapshot
            comparison still runs.
        review_unit: For a review run, the unit under review
            (``<domain>``, ``<domain>:<claim>`` or ``<domain>@<question>``).
            The run record then holds the hashes of the files under review
            and of what they import as the reviewer found them, and the
            hash of the review file when the run ends, which is what
            ``seal`` later compares against.
        review_kind: For a review run, what it reviews: ``content``, the
            unit itself, or ``calibration``, a challenge's calibration alone
            (``seal.review_scope``).
        bot: Act on GitHub as the bot instead of as the owner. Opt-in.
    """
    task: str = ''
    headless: bool = False
    permission: str = backends.GUARDED
    extra_args: tuple[str, ...] = ()
    allow_unlocked: bool = False
    review_unit: str | None = None
    review_kind: str = 'content'
    bot: bool = False


@dataclasses.dataclass(frozen=True)
class RunRecord:
    """What happened in one run. Stored as ``runs/<run_id>/run.json``.

    Attributes:
        run_id: Directory name of the run under ``runs/``.
        status: ``running``, ``completed``, ``failed`` (non-zero exit) or
            ``voided`` (the agent changed protected files, or in a bot run
            the owner's credentials).
        role: The role that was played.
        backend: The backend that played it.
        model: The configured model, or None for the agent's default.
        protocol: Protocol of the configured endpoint, or None.
        endpoint: Host of the configured base URL, or None.
        headless: Whether the run was non-interactive.
        permission: The permission level of the agent.
        base_commit: Git commit the run started from, or None.
        started: UTC start time, ISO 8601.
        finished: UTC end time, ISO 8601, or None while running.
        exit_code: Exit code of the agent, or None while running.
        frozen_violations: Protected files the run changed. Empty if clean.
        reviewed_unit: The unit a review run looked at, or None.
        reviewed_files: Hashes of the files under review when the run
            started: the unit's, and for a challenge the material of its
            calibration that exists.
        identity: The bot's login in a bot run, or None when the agent
            used the owner's own credentials.
        identity_violations: In a bot run, the owner's credentials that
            changed. Empty if clean.
        parent_run: For a run started from inside another run, that run's
            id; None otherwise.
        effort: The reasoning effort passed to the agent.
        user_config_loaded: What of the user's own configuration the agent
            may have loaded (module docstring, "What a run uses"). None in
            records written before this was recorded.
        reported_model: The model the agent says it used, or None.
        backend_version: The agent's version as it reports it, or None.
        token_usage: The agent's token counters for the run, or None.
        stopped_because: Why the launcher stopped the agent
            (``agent_guard``), or None.
        review_kind: What a review run reviewed, ``content`` or
            ``calibration``; None for another run.
        reviewed_imports: Hashes of the files that the files under review
            import, of other units, when the run started; None for another
            run.
        review_sha256: The hash of the review file that the review run was
            to write, when it ended; None if there was none, or for another
            run.
    """
    run_id: str
    status: str
    role: str
    backend: str
    model: str | None
    protocol: str | None
    endpoint: str | None
    headless: bool
    permission: str
    base_commit: str | None
    started: str
    finished: str | None = None
    exit_code: int | None = None
    frozen_violations: tuple[str, ...] = ()
    reviewed_unit: str | None = None
    reviewed_files: Mapping[str, str | None] | None = None
    identity: str | None = None
    identity_violations: tuple[str, ...] = ()
    parent_run: str | None = None
    effort: str | None = None
    user_config_loaded: tuple[str, ...] | None = None
    reported_model: str | None = None
    backend_version: str | None = None
    token_usage: Mapping[str, int] | None = None
    stopped_because: str | None = None
    review_kind: str | None = None
    reviewed_imports: Mapping[str, str] | None = None
    review_sha256: str | None = None

    @property
    def ok(self) -> bool:
        """Whether the agent exited cleanly and left frozen files alone."""
        return self.status == COMPLETED


def inherited_headless(environ: Mapping[str, str]) -> bool:
    """Whether the environment says that the launching run is headless."""
    return environ.get(HEADLESS_ENV, '').strip() == '1'


def inherited_bot(environ: Mapping[str, str]) -> bool:
    """Whether the environment says that the launching run is a bot run."""
    return environ.get(BOT_ENV, '').strip() == '1'
