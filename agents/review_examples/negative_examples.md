# Negative examples (human-curated, frozen)

Results judged NOT to be improvements. Read before proposing anything. A
human adds an entry after each review: what was claimed, why it was
rejected.

## Template entry

*   **Claim:**
*   **Why rejected:**
*   **Lesson:**

## Seed entries (generic)

*   **Claim:** a known theorem re-proved under a condition stated in a
    different norm or parametrisation.
    **Why rejected:** the same argument with different constants.
    **Lesson:** it counts only if the new condition holds at instances
    where the old one fails, and those instances matter. State the gain at
    concrete parameter values.
*   **Claim:** a generalisation whose strictness witness is a pathological
    instance with no interpretation.
    **Why rejected:** `StrictlyWeaker` is proved, but the extra coverage is
    a corner nobody would use.
    **Lesson:** witnesses must be interpretable instances of the model.
*   **Claim:** a theorem proved for a modified model, presented as a result
    about the source's model.
    **Why rejected:** not faithful to the frozen Setup.
    **Lesson:** a variant needs its own reviewed Setup and must be named as
    a variant in the first sentence.
*   **Claim:** a structural property of optimal or equilibrium behaviour,
    based on local optimisation or sampling.
    **Why rejected:** L5 evidence reported as a result.
    **Lesson:** label numerical findings as conjectures. Certify a small
    case or prove it.
*   **Claim:** a "first proof" of a property that an earlier paper in a
    neighbouring field had already established under another name.
    **Why rejected:** not novel. The Researcher searched only the source
    paper's own citation neighbourhood.
    **Lesson:** the Reviewer searches independently and before reading the
    Researcher's notes. Search by the mathematical statement, not by the
    application's vocabulary.
*   **Claim:** a convergence rate for learning dynamics, obtained with an
    update rule in which each player uses the other players' payoffs.
    **Why rejected:** the dynamics are not uncoupled, so the comparison with
    uncoupled baselines is meaningless.
    **Lesson:** the Setup must restrict the admissible algorithms
    explicitly.

## Entries from reviews

None yet.
