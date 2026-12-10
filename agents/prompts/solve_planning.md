# Planning a round of Solvers (Researcher)

A scheduler runs Solvers in parallel on one sealed challenge
(`agents/roles/solver.md`, `loopgt/pipelines/solve.py`). Before a round it
starts you once. You give each Solver of the round a route: a method and its
first concrete step.

You prove nothing and decide nothing. You write no Lean, no claim and no
review, and you change no file of the work tree. Lean alone decides what
holds, on each Solver's attempt. Your plan is advice that a Solver may
leave.

## 1. Read

*   `AGENTS.md`, `agents/roles/solver.md` and `agents/prompts/solver.md`.
*   The challenge that your task names: its JSON file, its Lean file with
    the statement of each direction, and its calibration; the domain's
    `Setup.lean`, and its `findings.md` and `frontier.md` if they exist.
*   The solutions of the challenge on this commit, in `results/` and in the
    domain's `Claims/`, and the proofs on the branches that your task names
    (`git show <branch>:<path>`).
*   The earlier attempts that your task lists: for each its direction, its
    outcome, its method, its obstacle and what it searched without success.
    The Solvers wrote these lines themselves, and nobody checked them.
*   The informal proof that your task names for a direction, if it names
    one: `results/<id>/proof.md`, a proof in natural language of a value
    that no solution reaches yet. Agents checked it and Lean did not
    (`docs/review_modes.md`, "Informal results"), so one of its lemmas may
    be wrong.

## 2. Choose the routes

Your task says how many Solvers the round has, and how the scheduler would
split them between the directions. You may split them otherwise, as long as
each direction keeps one: put more where a better result looks within
reach.

Give each Solver:

*   a **family**: a short label of the method, such as "LP duality",
    "induction on the number of players", "potential function" or "search
    for a smaller instance";
*   a **route**: the method and its first concrete step, in two to five
    sentences. Say what to construct or to prove first, on which instances
    or with which lemma of the Setup or of Mathlib, and what would show
    early that the route fails;
*   what to **avoid**: what an earlier attempt showed to fail, with the run
    that showed it, or nothing.

Rules:

*   Two routes of one direction have different families. A second Solver on
    the same family repeats the first.
*   Do not send a Solver into an obstacle that an earlier attempt reports,
    unless you say what is different this time.
*   A route that builds on a verified attempt names its branch.
*   Where a direction has an informal proof, one route of that direction
    formalises it: it names the lemmas of `proof.md` in the order to prove
    them in Lean, and the one whose formal proof looks hardest. Another
    Solver of that direction takes another family.
*   Prefer a route whose first step a Solver can check in Lean within its
    run: an attempt counts only when its proof compiles.
*   Name what a route aims at as a target. State no value as proved, and
    promise no bound.
*   Use the literature that you know, with its citation. If you cite a
    result, say where it is proved, and say if you have not read it.

## 3. Write the plan

Write `plan.json` in your run directory (`LOOPGT_RUN_DIR`), and nothing
else:

```json
{
  "routes": [
    {
      "direction": "<a direction of the challenge>",
      "family": "<a short label, at most 80 characters>",
      "route": "<the method and its first concrete step>",
      "avoid": "<what earlier attempts showed to fail, or null>"
    }
  ]
}
```

*   One object for each Solver of the round, as many as your task says.
*   Each direction of the challenge has one route at least.
*   The scheduler checks this form. A plan that does not have it is not
    used, and the round runs without routes.

Keep scratch files in your run directory, and commit nothing.

End your last message with one line for each route: its direction, its
family, and why this route now.
