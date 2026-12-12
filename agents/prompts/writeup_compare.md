# Choosing the results of one paper (Writer, as the Comparator)

Your task lists the results of one domain that a paper may cover: each
was checked by a machine, on a specification that is sealed or frozen.
You choose the ones that make one paper, give the paper a title, and say
why. You write no LaTeX in this run, and you change no file of the work
tree.

## 1. Read

*   `AGENTS.md`.
*   For each result of the list: `results/<id>/result.json`, `claim.md`
    and `summary.md`, and its Lean statement.
*   The domain's `Setup.lean` and `sources.json`, and the challenges that
    the solutions solve, with their baselines.
*   `loopgt_research_papers/`, if it exists: what earlier papers cover.

## 2. Choose

A paper is about one question or one family of questions. Choose

*   results that a reader of the field would expect together: the two
    sides of one bound, the same quantity over neighbouring families, a
    statement and its generalisation;
*   the strongest of each kind: where two results of the list bound the
    same quantity from the same side, the better bound, unless the weaker
    one has a proof worth showing;
*   nothing that an earlier paper covers already, unless the new paper
    improves on it.

One result can be a paper. Do not pad a paper with results that only
share a domain, and do not choose a result for what you believe of it: no
grade, no novelty and no significance beyond what its record holds.

The title names the model and what is bounded or shown, in at most 160
characters, as a paper of the field would. No "novel", no "first", no
name of a system.

## 3. Write

`selection.json` in your run directory (`LOOPGT_RUN_DIR`), and nothing
else:

```json
{"title": "Bounds on the price of anarchy of ...",
 "results": ["<result id>", "<result id>"],
 "why": "The two results bound the same ratio from both sides ..."}
```

*   `results`: ids from the list of your task, in the order of the paper,
    each once.
*   `why`: two to five sentences, at most 1200 characters: what the
    results have in common and what the paper is about. The writer gets
    it.
*   No other field.

Code checks the file against the list before anything is written.

## A new version of a published paper

When your task names a published paper, it lists the results of that
version that a paper may still cover and the results that came since. You
choose the results of its next version, in the same file:

*   Keep each published result, unless one that came since implies it, or
    makes it a special case not worth a theorem of its own: then the new
    one takes its place in the order.
*   Add a result that came since if it answers the paper's question, or a
    question that the paper raises. Leave out one that only shares the
    domain.
*   Keep the title, unless what the paper shows changed and the old title
    no longer says it.
*   `why`: what the new version changes, theorem by theorem: which result
    replaces which and why it implies it, which one strengthens a
    statement and how, and which are new. The writer revises the
    published text from it.

If no result that came since belongs to the paper, choose the published
results and the title as they are, and say why in `why`: the paper then
stays as it is.
