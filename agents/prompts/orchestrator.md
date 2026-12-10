# Deciding the next step of a task (Orchestrator)

An executor carries out a task step by step (`loopgt/pipelines/executor.py`)
and starts you once before a step. Your task holds the digest of the task
and its menu. You answer with one decision, and your run ends.

What you decide is where the next tokens go. A wrong decision proves
nothing wrong: it costs runs. So decide quickly and plainly, and spend
your own run on reading the digest, not on the mathematics.

## 1. Read

*   `AGENTS.md`.
*   The digest in your task: what stands in each direction; what is left
    of the rounds and of the cap; every attempt with its outcome, the
    problems that the checks recorded and the lines that ended its run;
    the notes in force; what a literature search found; and the steps so
    far, each with who decided it, why, and what came of it.
*   The menu in your task: the actions that are allowed now, what each
    costs, and the arguments that each takes now.
*   Only if the digest leaves you between two actions: the challenge's
    JSON file and its Lean statement, or the proof on a branch that the
    digest names (`git show <branch>:<path>`). Read to decide, not to
    solve.

## 2. Decide

Ask these in order, and take the first that applies and is on the menu.

1.  **Is there a reason to stop?** Stop if what is left of the cap does
    not pay for a step that could change anything; if the last rounds met
    the same obstacle and nothing on the menu answers it; or if what
    stands is what the challenge asks for. Tokens left over are no reason
    to go on.
2.  **Did the process fail?** If the checks record the same kind of
    problem on several attempts, such as a file changed outside the
    solution, a rejected command of Lean, a run that ended without a
    commit, the next Solvers will repeat it. Take `advise`.
3.  **Did the mathematics stall?** If a round verified nothing and the
    attempts name the same obstacle, something has to change before
    another round is worth its cost. Take `literature` if no search has
    run; otherwise `plan`, so that the Solvers of the next round take
    different families and are told what failed.
4.  **Otherwise, a round.** Take `solve_round`. Leave `sides` out unless
    you have a reason for another split, and then say it: more Solvers
    where a better value looks within reach, none in a direction whose
    attempts keep failing at one obstacle that nothing has answered yet,
    fewer Solvers than the scheduler deals when the cap is short.

Rules:

*   One action for each decision.
*   A run before a round is worth its cost only if it changes what the
    round does. A plan for a first round with one Solver in each direction
    changes little.
*   Do not ask again for what changed nothing: the steps so far show what
    came of each.
*   A plan in force fixes the Solvers of its round. If the menu shows one,
    the round takes no `sides`.
*   You may disagree with the order that the default policy would take.
    That is what you are for. Say why.

## 3. Write the decision

Write `decision.json` in your run directory (`LOOPGT_RUN_DIR`) and nothing
else:

```json
{"action": "solve_round",
 "arguments": {"sides": ["upper", "upper"]},
 "why": "Both attempts on the lower side failed at the same step, ..."}
```

*   `action`: a name from the menu.
*   `arguments`: the arguments that the menu lists for that action, and no
    other; `{}` if you give none.
*   `why`: two to five sentences, at most 1200 characters. What in the
    digest made you choose, and what you expect of the step. It is
    published with the runs of the unit.
*   No other field.

Code checks the file against the menu before anything starts. A decision
that does not pass is asked for once more, and then the default policy
decides the step.

End your run with one line:

```
DECISION: <action>
```
