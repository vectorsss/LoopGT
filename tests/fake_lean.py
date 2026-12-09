"""Fake Lean runners for a check of several targets.

A fake runner of the tests answers the command that checks one target
(``lean_audit.check_command``). ``one_by_one`` has it answer the command
that checks several (``lean_audit.group_command``) the way
``AuditCheck.lean`` does.
"""

from collections.abc import Sequence
import functools

from loopgt.core import lean_audit


def single_checks(command: Sequence[str]) -> list[list[str]] | None:
    """Returns the commands of ``lean_audit.check_command`` that check one
    by one the targets of a command of ``lean_audit.group_command``, in
    order; None for any other command."""
    command = list(command)
    program = str(lean_audit.CHECK_PROGRAM)
    if program not in command:
        return None
    first = command.index(program) + 1
    if command[first:first + 1] != [lean_audit.GROUP_FLAG]:
        return None
    split = command.index(lean_audit.MODULES_FLAG)
    words, modules = command[first + 1:split], command[split + 1:]
    singles = []
    while words:
        size = 3 if words[0] == lean_audit.CLAIM_FLAG else 2
        singles.append(command[:first] + words[:size] + modules)
        words = words[size:]
    return singles


def one_by_one(lean):
    """Has a fake Lean runner that answers the check of one target answer
    the check of several too, as the program does: target by target, each
    answer after the line that says which target it is. A check that the
    runner fails fails the whole command."""

    @functools.wraps(lean)
    def run(command, cwd):
        singles = single_checks(command)
        if singles is None:
            return lean(command, cwd)
        lines = []
        for index, single in enumerate(singles):
            code, output = lean(single, cwd)
            if code != 0:
                return code, output
            lines += [f'{lean_audit.TARGET_PREFIX}{index}', output]
        return 0, '\n'.join(lines)

    return run
