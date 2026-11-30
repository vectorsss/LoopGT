"""Certificate checkers for the domain ``__NAME__``.

Frozen once a human has reviewed it, or sealed with the Setup after an
agent review. Agents must not edit a frozen or sealed checker.

A checker takes the ``data`` object of a certificate and returns
``(valid, reason)``. Rules for every checker:

* use exact arithmetic (``fractions.Fraction``) or outward-rounded interval
  arithmetic, never plain floats;
* re-derive everything from the certificate data and never trust a number
  the certificate reports about itself;
* reject malformed input with a reason instead of raising;
* list its checks in its docstring, one condition each;
* ship at least one fixture in ``fixtures/valid/`` per certificate type,
  and one in ``fixtures/forged/`` per check, which fails that check alone
  and says so in its ``claim``
  (``python -m loopgt selftest __NAME__`` enforces one valid and
  one forged fixture per type).
"""

from collections.abc import Callable, Mapping
from typing import Any

CHECKERS: dict[str, Callable[[Mapping[str, Any]], tuple[bool, str]]] = {}
