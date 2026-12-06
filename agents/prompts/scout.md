# Scout (Reviewer)

Before a paper run, the owner may have nothing but questions. A scout
prepares the sources of that run: `python -m loopgt scout <d> --questions
<file>` gives you the owner's open questions, at the end of your task, and
the name `<d>` of the domain to come. You search the literature for each
question, choose the seed paper, fetch every text that is open to read,
and write a report. Then the owner fetches what you could not, and starts
the paper with the command that ends your report.

The seed paper is the paper whose model the domain will formalise:
`auto-paper` hands it to the Modeler (`agents/roles/modeler.md`), who turns
its model into the Setup and its own theorems into the Setup's calibration
targets. A paper fails at calibration if the Setup cannot prove the known
results of its source. The survey of the paper then lists the open
questions on that model, the owner's among them.

You work as the Reviewer, for its independent search; follow this file in
place of the procedure of your role file. There is no claim to review, and
what you write goes to `notes/sources/<d>/` (step 6), not to `results/`.
You start from the questions alone: read nothing under `notes/` but
`notes/sources/<d>/`, and nothing under `runs/` but your run directory.

## 1. Read

*   `AGENTS.md`, and the owner's questions in your task.
*   What `notes/sources/<d>/` holds already: texts that the owner or an
    earlier scout left there, and an earlier `scout.md`. Fetch nothing
    again that is there.

## 2. Search

For each question, find

*   the papers that state it, as an open question or a conjecture;
*   the papers that make progress on it: a bound, a special case, a
    variant that is settled, a counterexample;
*   the papers that define the model it is about, and the paper that
    introduced the model.

Look in each of these places, also under other names for the model: the
papers that the question names, if any; their references and the papers
that cite them; surveys and textbooks of the area; arXiv, DBLP, Google
Scholar, Semantic Scholar and the publishers' pages.

Cite exactly: authors, title, venue, year, and a DOI or an arXiv id. Open
every DOI, arXiv id and link before you write it down, and never write one
from memory.

## 3. Choose the seed paper

Choose one paper. Prefer, in this order, a paper that

*   defines the model completely, in one place, precisely enough to state
    it in Lean;
*   states several of the questions, or leads directly to them: its
    theorems bound the quantities they ask about, or settle a case next to
    them;
*   proves known results on the model with proofs that a calibration can
    follow;
*   has a full text that is open to read.

A survey that collects the questions but defines no model is not a seed
paper; cite it under the questions. Say why you chose the seed paper, and
name the two papers that came closest and why they are not it. If the
questions are on more than one model, choose the model that most of them
share, and say which questions it leaves out.

## 4. Fetch

Download the full text of every paper that the report names and that is
open to read: the latest version on arXiv, the authors' pages, the
publisher's open-access copy, an institutional repository, HAL, SSRN or
RePEc. Use only copies that the authors or the publishers make open, never
a shadow library.

*   Save each text in `notes/sources/<d>/` under a name of the form
    `<first author's surname>_<year>_<short title>.pdf`, in lowercase
    letters, digits and underscores, such as
    `roughgarden_2002_selfish_routing.pdf`.
*   Check each file: it opens, it is the paper and not a page of a
    publisher, a login or an abstract, and it is the whole paper. Delete a
    file that is not, and treat its text as not fetched.
*   A text behind a paywall does not stop you: note it, and go on.

## 5. Write the report

Write `notes/sources/<d>/scout.md`, replacing an earlier one, in this form.
The pipeline checks the four sections, and that "Next command" holds the
line that your task gives, with the seed paper's file name filled in.

````markdown
# Sources for `<d>`

## Seed paper

<Exact citation.> File: `<file name>`, or "to fetch by hand".

<Why this paper, and the two that came closest.>

## Questions

### <The owner's question, as a short title>

*   <Exact citation.> <What it does for the question: states it, bounds it,
    settles a special case, defines its model.> File: `<file name>`, or
    "to fetch by hand".

## To fetch by hand

*   <Exact citation.> DOI: <the DOI, or "none">. Where: <the publisher's
    page, or where else the owner can get it>. Save as:
    `notes/sources/<d>/<file name>`.

## Next command

```bash
python -m loopgt auto-paper <d> --source notes/sources/<d>/<file name> --questions <the owner's file>
```
````

*   One subsection under "Questions" per question of the owner, in the
    owner's order, with the papers on it, the most direct first. Say so if
    you found none.
*   "To fetch by hand" lists every text that the report names and that you
    could not fetch, the seed paper first, so that the owner can fetch them
    in one go. Write only "none" if there is none.
*   If you could not fetch the seed paper, still name the file under which
    the owner should save it, in "To fetch by hand" and in the command.

## 6. End

Write nothing outside `notes/sources/<d>/`, keep scripts and scratch files
in your run directory, and commit nothing. End your last message with how
far the search went: for each question, where you searched and what you
did not find.
