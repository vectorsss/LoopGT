# Trust levels

Every reported result carries exactly one level: that of the weakest
component it depends on. A paper about results carries theirs in its
`README.md` (`docs/agents.md`, "A paper about results").

| Level | Checked by | Trusts | Here |
|---|---|---|---|
| L1 | Lean kernel via `python -m loopgt audit`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), certificates that the kernel checks by `decide +kernel` included | the Lean kernel and the frozen Setup | `lean/`; the data of such certificates in `results/<id>/lean_certificate.json` |
| L2 | another proof assistant (Isabelle/HOL, Coq, KeYmaera X) | that system's kernel | not set up |
| L3 | Lean plus a human-approved literature axiom | the cited theorem and its transcription | `registry/` |
| L4 | a frozen checker with exact or outward-rounded arithmetic, via `python -m loopgt verify` | the checker's implementation | `domains/<d>/checkers.py`; the certificates in `results/<id>/` |
| L5 | floating point, sampling, local optimisation | nothing | `runs/` |
| I | agents that read a proof in natural language | those agents: no machine read the proof | `results/<id>/proof.md` |

Rules:

*   An L5 observation is evidence. It is never reported as a theorem, and
    the ledger refuses the statuses `verified`, `approved` and `accepted`
    for it.
*   A result that combines components takes the weakest level. A Lean
    theorem that relies on a certified numerical bound is L4, not L1.
*   A result at level I is an *informal result*: a proof in natural
    language of what a sealed, calibrated challenge asks. Lean read its
    statement and nothing of its proof, so the ledger refuses `verified`,
    `approved` and `accepted` for it as well, and it is never counted with
    the results that a machine checked. A solution of the same challenge
    may later prove it in Lean, or contradict it
    (`docs/review_modes.md`, "Informal results").
*   Every level also trusts that the Setup matches the source. If the
    Setup is wrong, every audit still passes. The trust level says nothing
    about that. The *review level* does (`docs/review_modes.md`): `human`
    if a person compared the Setup with the source, `agent` if only an
    agent did. Report both: "L1, review level agent" is a machine-checked
    proof about a specification no human has read.
