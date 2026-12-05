"""The checks of gate.yml, which judge what a pull request changes.

They run from main, never from the pull request: protected paths
and who owns them (``protected``, ``maintainers``), commit
messages, result reviews, source records, run records and the
results index. What a pull request does to ``sealed.lock`` is
checked with the protected paths (``lock_rules``) and with the
result reviews (``seal_checks``). The pull request of a whole paper
is checked stage by stage (``stages``).
"""
