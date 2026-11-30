"""Checks that decide whether a pull request is acceptable.

The workflows in ``.github/workflows`` run these modules from a copy of the
base revision, never from the pull request under test, so that a pull
request cannot change the checks it is judged by. ``docs/ci.md`` describes
what each workflow checks and why.

``gate`` holds the checks of gate.yml, ``lean`` the Lean job of ci.yml,
and ``git`` the read-only git queries they share.
"""
