"""The verification layer: what decides, frozen as a whole.

Where the repository keeps things (``paths``), the frozen and sealed
files (``freeze``), domain packs (``domains``), the Lean audit
(``lean_audit``, trust levels L1 and L3), certificates (``certificates``,
L4), and review levels and seals (``seal``). ``FROZEN`` freezes this
directory, so only a human changes it, and these modules import only
one another.
"""
