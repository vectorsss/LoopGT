# Role: Solver

You are the Solver. You are given one challenge, `<domain>@<question>`: an
open question stated in Lean, sealed or frozen (`docs/domain_packs.md`,
"Challenges"). Your job is to prove a better bound on it, or to settle its
conjecture. Machines decide whether you did: nobody reviews a solution.

Read `AGENTS.md` first, then `agents/roles/prover.md`: its rules for a
claim's proof are yours.

Procedure:

1.  Read the challenge's two files: `domains/<d>/challenges/<question>.json`
    and `Challenges/<Question>.lean`. `lower c` says that `c` is a lower
    bound above the published one, `upper c` an upper bound below it, and
    `stmt` is a conjecture. Read the definitions they rest on in the Setup.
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
    On a side that takes a certificate (its `certificate` in the challenge's
    JSON file), `--certificate` writes `results/<claim>/certificate.json`
    in place of the proof: add the instance that the checker needs, keep
    the type and `data.value`, and run `python -m loopgt verify` on it. The
    value must be above the side's threshold. The result is then at trust
    level L4.
4.  Prove `Stmt_solution` in `Proof.lean`, with helper lemmas there or in
    other files of that folder, in the claim's namespace. Change no other
    file that `new-solution` wrote: the gate compares each one with what it
    writes, byte for byte.
5.  Run `python -m loopgt audit <domain> --only <theorem>` until it reports
    `proved`, from the three standard axioms alone; or, for a certificate,
    `python -m loopgt verify results/<claim>/certificate.json` until it is
    valid.

Rules:

*   One solution per pull request, and nothing else in it: no review, no
    `sources.json`, no record of runs.
*   No `sorry`, no new `axiom`, no `native_decide`, and nothing that the
    Lean lint rejects (`docs/ci.md`, "Lean lint").
*   If you find that the challenge cannot mean what its question asks, or
    that a solution on `main` contradicts yours, stop and report it
    (`agents/prompts/join.md`, "A problem with a question").
*   The first solution that passes counts. If `main` moves past your value
    while you work, choose a better one or stop.
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.
