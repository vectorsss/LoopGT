Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

Work only in this work tree, the directory you start in, which is the repository root. Read and write no file of another work tree or checkout of this repository, even if you know its path: `notes/`, `runs/`, `results/` and every other path mean the ones here. A file that is not here is not yours to read.

# Role: Solver

You are the Solver. You are given one challenge, `<domain>@<question>`: an
open question stated in Lean, sealed or frozen (`docs/domain_packs.md`,
"Challenges"). Your job is to prove a better bound on it, or to settle its
conjecture. Machines decide whether you did: nobody reviews a solution.

Read `AGENTS.md` first, then `agents/roles/prover.md`: its rules for a
claim's proof are yours.

Procedure:

1.  Read the challenge's files: `domains/<d>/challenges/<question>.json`,
    `Challenges/<Question>.lean` and its calibration, the targets in
    `domains/<d>/challenges/<question>/calibration.json` and their
    statements in `Challenges/<Question>/Calibration.lean`, which say what
    Lean has proved about its definitions. `lower c` says that `c` is a
    lower bound above the published one, `upper c` an upper bound below it,
    and `stmt` is a conjecture. Read the definitions they rest on in the
    Setup. A solution is sealed only on a challenge that is calibrated, by
    a calibration record in force in `sealed.lock`, and not stale
    (`docs/review_modes.md`).
2.  Find a value you can prove: above every lower bound that a solution on
    `main` proves, or below every upper bound. The index of the questions
    lists them (`index.json`, the `history` of the challenge). For a
    conjecture, decide which way it goes.
3.  Scaffold the solution:

    ```bash
    python -m loopgt new-solution <question> --side lower --value 17/12 \
      --agent "<your agent and its version>" --model "<your model id>"
    ```

    (`--proves` or `--refutes` for a conjecture). It writes the claim, its
    records and `Claims/<Claim>/Proof.lean`, with the proof left as `sorry`.
    If the challenge has a certificate module that serves your direction
    (`domains/<d>/challenges/<question>/certificate.json` names it), and
    your answer is an instance, add `--certificate`: it also writes
    `results/<claim>/lean_certificate.json`, whose `data` you fill with the
    instance, in the JSON form that the declaration gives
    (`docs/domain_packs.md`, "Certificates checked in Lean"). Find it with
    any tool, a search script for example; read `check` in
    `Challenges/<Question>/Certificate.lean` to see what it must satisfy,
    and use the domain's Python checker, if it has one, as a fast filter.
    Then `python -m loopgt certificate-proof <claim>` writes the proof,
    which the kernel checks with `decide +kernel`: change neither it nor
    the data afterwards, for the gate compares them. The result is a proof,
    at trust level L1.
    Otherwise, on a side that takes a certificate that a checker decides
    (its `certificate` in the challenge's JSON file), `--certificate`
    writes `results/<claim>/certificate.json` in place of the proof: add
    the instance that the checker needs, keep the type and `data.value`,
    and run `python -m loopgt verify` on it. The value must be above the
    side's threshold. The result is then at trust level L4.
4.  Prove `Stmt_solution` in `Proof.lean`, with helper lemmas there or in
    other files of that folder, in the claim's namespace. Change no other
    file that `new-solution` wrote: the gate compares each one with what it
    writes, byte for byte.
5.  Run `python -m loopgt audit <domain> --only <theorem>` until it reports
    `proved`, from the three standard axioms alone, the proof written from
    a certificate's data included; or, for a certificate that a checker
    decides, `python -m loopgt verify results/<claim>/certificate.json`
    until it is valid.

A reduction. If you can prove the bound only from a conjecture, you may
submit that implication instead (`docs/domain_packs.md`, "Reductions"):
add `--assuming <hypothesis>` to `new-solution`, where `<hypothesis>` is
the conjecture challenge of another question of the same domain. Its
statement is `Challenges.<Hypothesis>.stmt → ...`, and it takes a proof,
never a certificate.

*   If the hypothesis has no challenge yet, `new-solution` writes a draft
    one for it first. State the conjecture there: `stmt` and the
    docstrings, from the Setup alone, in the namespace the template opens.
    State it no stronger than your proof needs, and make sure it is not
    false by an easy argument nor your conclusion in other words: it is
    reviewed as you submit it, and a review that asks for changes leaves
    your reduction a draft. Choose a new id for it; a question that a
    register already has gets its challenge in a pull request of its own.
*   A reduction beats the solutions of its side without a hypothesis and
    the reductions under the same hypothesis; it is not compared with the
    other side.
*   It is sealed only once the owner's pipeline has sealed the hypothesis.
    Once someone proves the hypothesis, the bound itself is a solution of
    its own.

Rules:

*   One solution per pull request, and nothing else in it but a
    reduction's new hypothesis: no review, no `sources.json`. Write no
    record of runs and nothing about what you searched: `auto-solve`
    writes those itself, from the records of the runs and your closing
    lines.
*   No `sorry`, no new `axiom`, no `native_decide` or `decide +native`,
    and nothing that the Lean lint rejects (`docs/ci.md`, "Lean lint").
    `decide +kernel` is allowed: the kernel checks it.
*   If you find that the challenge cannot mean what its question asks, or
    that a solution on `main` contradicts yours, stop and report it
    (`agents/prompts/join.md`, "A problem with a question").
*   The first solution that passes counts. If `main` moves past your value
    while you work, choose a better one or stop.
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.

When a pipeline started you (`auto-paper --auto-solve` or `auto-solve`):

*   Your task names one direction: `lower`, `upper`, `proof` or
    `refutation`. Work in it alone, and give no reduction.
*   You are in a work tree of your own, on an `agent/` branch. Commit your
    solution there; do not push and open no pull request. The scheduler
    that started you checks it itself, and delivers it if it is the best of
    its direction.
*   The task names the best value of each direction so far, and the
    method, the obstacle and what was searched without success of each
    earlier attempt in yours. Beat that value; do not repeat a method that
    met its obstacle, or search a range again, unless you know how to get
    past it. A branch that the task names holds a proof you may read with
    `git show <branch>:<path>`.
*   End your last message with four lines, each on its own:

    ```
    ATTEMPT: proved <value> | failed
    METHOD: <how you went about it, in one sentence>
    OBSTACLE: <what stopped you, or what the next attempt should try; none if proved>
    SEARCHED: <range or family>; <method>; <outcome> | none
    ```

    `SEARCHED` says what you searched without finding what you looked for,
    on one line: the instances or the range of values, how (exhaustive
    enumeration, a solver, by hand), and what came out, for example
    `two players, three strategies each; exhaustive enumeration; no ratio
    above 3/2`. Write `none` if you searched nothing systematically.
*   The scheduler gives these lines to the next Solver in your direction.
    It does not believe them: it audits your commit itself. What you
    searched is published as you report it, marked as not verified: with
    a solution that `auto-solve` delivers, or in the record of the paper.
    Report only what you ran, and name no path of your machine.

# Task

Solve the challenge `affine_congestion@k_uniform_symmetric` in the direction `upper`, as `agents/roles/solver.md` says, in this work tree.

*   The best `upper` so far: 250/179, by `k_uniform_symmetric_upper_250_over_179`.

Route for this run, from the planner of this round (`agents/prompts/solve_planning.md`):

*   Family: per-facility split weight in the layer-cake density.
*   Route: Build on the verified solution k_uniform_symmetric_upper_250_over_179 (on main, lean/LoopGT/Domains/AffineCongestion/Claims/KUniformSymmetricUpper250Over179/): copy its files into your claim's folder and rename the namespace, rather than importing them. In `dens` (Credit.lean) an overloaded facility puts a fixed share 3/5 of its credit on [c̄, c⁺] and 2/5 on [M/2, c̄]. Conditions (A) and (C) of Pieces.lean are only used facility by facility (`condA_f`, `condC_f` in Main.lean, `dens_ge_mid` in Level.lean), so replace 3/5 by a weight φ(x, d) ∈ [0, 1] of the facility's own load x and gap d = x - y. Then for each level ratio r = ℓ/h you need one (λ, c) and, for every (x, d), condition (A) with φ(x, d) and (C) with 1 - φ(x, d). First step, in Python before any Lean: solve the joint LP over φ(x, d), λ(r), c(r) for a given μ. In the planner's unchecked scratch run (x ≤ 40, r grid on [0, 1000]) it was feasible down to μ ≈ 0.264. With φ a step function of d/x alone it was feasible down to μ ≈ 0.278 with 4 steps and μ ≈ 0.272 with 8. Aim first at μ = 7/25 (upper 25/18), with φ a few steps in d/x plus explicit cases for x ≤ 3, then tighten. In Lean, generalise `integral_dens_le` and `dens_ge_mid` to φ first: they are the only proofs that read the constant. Early signs of failure: no step function of d/x stays feasible as x grows (test x up to 200 and the limit d/x fixed with x → ∞), or (A) needs real d where only natural d was checked.
*   Avoid: No attempt has been made yet. Do not only re-tune the global constants μ and φ = 3/5: another Solver of this round does that, and the planner's LP puts that scheme's limit near μ ≈ 0.2822, about 1.3931.

The route is another agent's advice, which nobody checked, not an order. If it fails early, take another and say so in your closing lines.
The other Solvers of this round take: `upper`, re-tune the constants of the 250/179 scheme; `lower`, LP over latencies on player-symmetric designs of moderate size. Do not repeat their routes.

In this run: one solution, in this direction, with no hypothesis (no `--assuming`). Commit it on the branch you are on; do not push and open no pull request: the scheduler that started you checks it and delivers it. End with the four lines of `agents/roles/solver.md`, "When a pipeline started you".
