# Method

What this site shows, who made it, and how far it can be trusted.

## In short

*   Agents read a paper, write its definitions and statements in Lean 4, and
    prove them. Then they look for new results on that model.
*   Lean checks every proof. It does not check that a statement says what the
    paper says, or that a result is new. Agents judge both, and say how.
*   A human can review a model and a result. The badges beside each model
    and each result say whether that has happened, and the overview counts
    what a human has reviewed. Until a human has, nothing here is final.

## From a paper to a result

The pictures above show the seven stages of a paper, the paper that is
written about its results, the recheck that comes later, and who does the
work of each: agents propose, machines verify, people judge. A source is a
paper or a question of your own; a question starts with a search of the
literature, and skips the model if one exists (`docs/agents.md`, "A whole
paper").

1.  **Model.** A paper is yours, or one that an agent, scout, finds from a
    list of open questions, with the texts it cites. An agent, the Modeler,
    writes the definitions and the statements of the paper in Lean, the
    *Setup*. Another, the Setup Reviewer, compares them with the paper,
    definition by definition. An approved Setup is *sealed*: its files cannot
    change any more.
2.  **Reproduction.** A Prover proves the paper's own theorems on the model,
    before anything new is tried. A model that cannot prove what its paper
    proves is not used.
3.  **Survey.** A Researcher searches the literature and lists what is open on
    the model and its near variants, with the best bounds it found: the
    *open questions*, the most important first. A Reviewer ranks them again
    without seeing that order, and drops a new question that is not open or
    not precise; the two orders are merged.
4.  **Challenge.** First the ways in which an open question could be misread
    are listed. Then the Modeler states it in Lean, with the known bounds as
    its baselines and the records of the sources it cites, and writes its
    *calibration*: small facts about its definitions, among them one that
    each misreading would get wrong. A Prover proves them in Lean, and the
    Setup Reviewer checks that the statement says what is open. Sealed with
    its calibration, it is a *challenge*.
5.  **Claim or solution.** The Researcher proposes a claim: a formal statement,
    the baseline it improves, and a proof. On each calibrated challenge,
    Solvers work at once, each in a tree of its own (*auto-solve*), and the
    best solution of each side is kept: a better bound, or a proof or a
    refutation of a conjecture. Anyone may run auto-solve, or solve by hand,
    on their own copy of the repository. A solution's statement is the
    challenge's, reviewed already, so Lean's check is all it needs: it skips
    the review.
6.  **Review.** Before each review an agent tries to refute the claim from its
    English statement alone. The Reviewer then starts in a fresh context and
    takes the claim for wrong, known or overstated until it fails to show so.
    It searches the literature itself before it reads the evidence, checks
    the proof and the sources, and gives a verdict and a grade. A claim can
    go through five rounds. A claim graded substantive is reviewed again,
    blind, by another model, and sealed only if both approve.
7.  **Seal.** An approved claim is sealed with its review, and a proved
    solution is sealed. Neither can change any more. Surveys that come later
    start from the sealed results.
8.  **Write-up.** A Writer writes a paper about sealed results: an
    article for peer review, with full proofs. Another agent, the verifier,
    compares each theorem of the text with its Lean statement, and the
    paper is written again until it agrees. The pipeline builds the PDF and
    writes the levels and the Lean names of the results from the records,
    and a person merges the paper (`auto-writeup`).
9.  **Later: recheck.** What a review could not read in full stays listed
    with the result, the challenge or the model, and the report of the
    paper lists the texts to fetch. Once a person has them, a reviewer
    reads them and checks what is sealed against them (*recheck*). If a text
    contradicts nothing, the list gets shorter. If it contradicts prose
    alone, which no statement, baseline or grade rests on, the prose is
    corrected and the correction reviewed on its own, while the seal stays
    (*correct*). Anything more goes to a person, who may unseal the unit and
    have it revised and reviewed in full.

Each stage is also a command of its own (`docs/agents.md`): `auto-paper`
runs the first seven for one paper, as one pull request, and
`auto-setup`, `calibrate`, `auto-challenge`, `auto-solve` and
`auto-research` run one. `auto-writeup` writes the paper of stage 8.
`recheck` and `correct` come later, when the texts are in. `auto-solve` is the one a contributor runs most: it takes one
question, and its solutions are checked by Lean alone.

## Who picks each step

A command runs its task as steps. Code gives the menu of the steps that may
come next, for example another round of Solvers, a planner before it, a
search of the literature, or the stop, and runs and records the one that is
picked (the executor). By default a fixed order picks it. With
`--orchestrator`, an agent, the Orchestrator, picks it instead, in one short
run for each step, from the menu and the record of what happened so far; it
starts no run itself, changes no file and judges no result. Either way the
task stops at its budget of tokens (`docs/agents.md`, "Actions, the executor
and the Orchestrator").

## How much a run does

A whole paper takes many agent runs. A challenge, for example, took about
an hour on a recent paper. A *profile* says how much a command does, so that
a run fits a plan and does not take all day (`docs/agents.md`, "Profiles"):

| Profile | For | Challenges | Rounds of review | Solvers | Research |
|---|---|---|---|---|---|
| `standard` (default) | a large plan, as Claude Max 20x | the 4 that the survey ranks first | 2 | 2 at once, 1 round | 1 candidate |
| `lite` | a small plan, as Claude Max 5x | the 2 first | 2 | 1, 1 round, on a cheaper model | none |
| `full` | everything | all | 3 | 2 at once, 2 rounds | 1 candidate |

The questions left out stay open for a later run. A cheaper model proves
less but never makes a result wrong, since Lean checks every proof; the
Reviewers keep the model that you set. `--estimate` says what a run would
take, in tokens and time, before it starts, from the papers already run;
`--budget` stops a run once it has used so many tokens, and the next run goes
on from there.

## What a machine checks

*   **The proof.** Lean's kernel checks it against the sealed statement. The
    audit allows only Lean's three standard axioms, and it runs on every change
    of the repository.
*   **No empty claims.** Some statements hold of themselves when no instance
    meets their conditions. A claim that uses one must also show, beside it,
    that an instance exists, or the audit reports it as vacuous. Whether the
    claim's own hypotheses can hold, the review judges.
*   **A solution's statement.** A solution keeps the statement of its challenge
    word for word; only its proof is new.
*   **The seals.** A sealed or frozen file that changes is noticed in every run
    and on every change.
*   **The records.** The form of every source record, and that a sealed one
    only grows.

The *trust level* says what a result rests on.

| Level | Meaning |
|---|---|
| L1 | proved in Lean with the standard axioms only |
| L2 | proved in another proof assistant |
| L3 | proved in Lean from a published theorem that a human approved |
| L4 | checked by a certificate checker with exact arithmetic |
| L5 | a numerical observation, never a theorem |
| I | a proof in natural language that agents checked and no machine did |

## What agents judge

*   **Faithfulness.** Whether a statement says what the paper says.
*   **The grade.** How much a sound result matters against the strongest
    baseline that the Reviewer found.

    | Grade | Meaning |
    |---|---|
    | Substantive | new, meaningful and more than a standard argument |
    | Incremental | new, but its gain is small |
    | Known | sound, but already in the literature or a standard corollary |

*   **Relations.** What a paper is to a result, and whether the result improves
    its bound or answers its question.
*   **Findings and open questions.** What writing a paper in Lean showed about
    it, and what is open on its model. No one has reviewed these, so a bound
    in an open question is a lead, not a baseline.
*   **What else they write.** The summary of each result, and the account of
    how each statement of a paper was reproduced, come from the agents that
    did the work. No one has reviewed these either.

The *review level* says who compared a specification with its source: nobody
yet (draft), an agent, or a human. A result takes the lowest level of its
model, its claim and every model or earlier claim that its statement builds
on.

## What people do

*   **The specification.** A person compares a Setup with its paper, item by
    item on its checklist, and freezes it. A challenge can be reviewed the same
    way. Either raises its review level to human.
*   **What matters.** The work on a paper reaches the repository as one pull
    request, and a person decides whether to merge it. Where two Reviewers of
    a substantive claim disagree, a person decides too.
*   **The texts that agents could not read.** A person fetches them, and a
    recheck has them read. What it finds wrong beyond prose, a person
    decides on.

## Relations between papers and results

The site adds no judgement of its own. It shows what the source records of the
results say, in these words.

| Words | In the record |
|---|---|
| Source of the model | the paper is the source record of a model |
| New results that start from this paper | a result graded substantive or incremental has the paper's model |
| Results graded known | a result graded known has the paper's model |
| Not graded yet | another result has the paper's model |
| Bound advanced | the result proves a better bound than the paper's |
| Bound cited | the result cites the paper's bound and does not improve it |
| Question answered, or answered in part | the result answers the paper's question |
| Question cited | the paper poses a question that the result does not answer |
| Contains, at least in part | the paper already contains the result, or a part of it |
| Construction used | the result uses a construction of the paper |

A record also says how far its writer read the paper. If that was not in full,
the paper says so wherever it is listed.

## One paper, several records

Every result lists its own sources, so a paper can have many records. Two
records are of one paper if they have the same DOI, the same arXiv id without
the version, or the same title and authors where the identifiers do not say
otherwise. So a preprint and its published version are one paper, which shows
the published one first. Pairs that only look alike stay apart.

## Dates

Dates come from the records and their git history. An event has the time at
which the agent's run started where the record names the run, and otherwise the
date of its commit.

## What is not here

*   The literature. Only papers that a model or a result cites are on record.
*   Claims that were dropped before they were merged, and most that were graded
    known: their lesson is kept in the repository instead.
*   Anything that a person wrote about a result, except for this page and the
    fixed words of the site.

If a page misreads your paper, open an issue in the repository.
