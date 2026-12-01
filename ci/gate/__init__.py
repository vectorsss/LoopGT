"""The checks of gate.yml, which judge what a pull request changes.

They run from main, never from the pull request: protected paths
and who owns them (``protected``, ``maintainers``), commit
messages, result reviews, source records, run records and the
results index. The pull request of a whole paper is checked stage
by stage (``stages``).
"""
