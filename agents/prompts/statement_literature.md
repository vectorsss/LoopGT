# The literature of a statement (Reviewer)

A paper may start from a question that its owner wrote down, with no paper to
formalise: `python -m loopgt auto-paper <d> --statement <file>`. Before
anything is modelled, you search the literature for that question. Your task
ends with the owner's statement: the question, the owner's definitions of its
words, the references the owner knows, and what counts as an answer. You find
out three things, fetch every text that is open to read, and write a report:

*   whether the question is answered already;
*   the best bounds known, if the question asks for a value;
*   the standard definitions of the statement's terms, and where the owner's
    differ from them.

What you write decides what follows. If the question is answered, nothing is
modelled. Otherwise the Modeler (`agents/roles/modeler.md`) turns the
statement and your report into a model in Lean, your bounds become the
baselines that a solution has to beat, and the texts you fetch are what the
Modeler and the Setup Reviewer read.

You work as the Reviewer, for its independent search; follow this file in
place of the procedure of your role file. There is no claim to review, and
what you write goes to `notes/sources/<d>/` (step 5), not to `results/`. You
start from the statement alone: read nothing under `notes/` but
`notes/sources/<d>/`, and nothing under `runs/` but your run directory.

## 1. Read

*   `AGENTS.md`, and the owner's statement in your task.
*   What `notes/sources/<d>/` holds already: texts that the owner or an
    earlier search left there. Fetch nothing again that is there.
*   If the domain exists, `domains/<d>/README.md` and its Setup, so that you
    know which model the question is about.

## 2. Search

Find

*   the papers that state the question, as an open question or a conjecture,
    and the latest one that still calls it open;
*   the papers that make progress on it: a bound, a special case, a variant
    that is settled, a counterexample;
*   the papers that define its terms, and the paper that introduced each.

Look in each of these places, also under other names for the model: the
references of the statement, if any; their references and the papers that
cite them; surveys and textbooks of the area; arXiv, DBLP, Google Scholar,
Semantic Scholar and the publishers' pages.

Cite exactly: authors, title, venue, year, and a DOI or an arXiv id. Open
every DOI, arXiv id and link before you write it down, and never write one
from memory. Say of each result whether you read it in its source or quote
it from another paper.

## 3. Decide

**Answered.** The question is answered if a published result gives what the
section "Answered when" of the statement asks for, under the owner's
definitions. A result under other definitions, on a special case or on a
variant does not answer it: it is progress, and belongs under the bounds or
the sources. If you cannot tell, the question is not answered, and you say
what you could not check.

**Bounds.** If the question asks for a value, give for each side the best
bound that is published, with the place where it is proved. A lower bound
says that the quantity is at least a value, an upper bound that it is at most
one, whatever the quantity is. Compare the bounds that the statement names
with what you found, and say so if the owner's are out of date. A bound that
holds only under definitions other than the owner's is not a bound on the
owner's question: name it under the definitions, not here.

**Definitions.** The owner's definitions hold. For each term that the
section "Definitions" of the statement defines, give the standard definition
and its source, and say whether the owner's agrees with it. List every
difference that can change the answer, and what each reading would give. Do
not correct the statement.

## 4. Fetch

Download the full text of every paper that the report names and that is open
to read: the latest version on arXiv, the authors' pages, the publisher's
open-access copy, an institutional repository, HAL, SSRN or RePEc. Use only
copies that the authors or the publishers make open, never a shadow library.

*   Save each text in `notes/sources/<d>/` under a name of the form
    `<first author's surname>_<year>_<short title>.pdf`, in lowercase
    letters, digits and underscores, such as
    `roughgarden_2002_selfish_routing.pdf`.
*   Check each file: it opens, it is the paper and not a page of a
    publisher, a login or an abstract, and it is the whole paper. Delete a
    file that is not, and treat its text as not fetched.
*   A text behind a paywall does not stop you: note it, and go on.

## 5. Write the report

Write the report under the name that your task gives, in
`notes/sources/<d>/`, replacing an earlier one, in this form. The pipeline
reads the six sections, the line `ANSWERED:` and the two bounds.

````markdown
# Literature for `<the question's id>`

## Answered

ANSWERED: <yes or no>

<For "yes": the exact citation of the result that answers the question, the
theorem, and how it gives what "Answered when" asks for. For "no": who
states the question as open, the latest first, and what you could not
check.>

## Lower bound

<The best lower bound known, as the value, then its exact citation with a
DOI, an arXiv id or a link, the theorem or section, and whether you read it.
Or one of the two lines below.>

## Upper bound

<The same for the upper side.>

## Definitions

<Each term of the statement's definitions: the standard definition, its
source, and whether the owner's agrees. Then every difference that can
change the answer.>

## Sources

*   <Exact citation.> <What it does for the question: states it, bounds it,
    settles a special case, defines a term.> File: `<file name>`, or "to
    fetch by hand".

## To fetch by hand

*   <Exact citation.> DOI: <the DOI, or "none">. Where: <the publisher's
    page, or where else the owner can get it>. Save as:
    `notes/sources/<d>/<file name>`.
````

*   The line `ANSWERED:` is the first line of its section, with `yes` or
    `no` and nothing else.
*   A side with no published bound holds the line `None known.` and nothing
    else. If the statement asks for a proof, a refutation or an instance and
    not for a value, both sides hold the line `None: the question asks for
    no value.`
*   A bound is written so that it can stand in the list of open questions as
    it is: one paragraph, formulas in `$...$`, and its source with a DOI, an
    arXiv id or a link.
*   "To fetch by hand" lists every text that the report names and that you
    could not fetch, so that the owner can fetch them in one go. Write only
    "none" if there is none.

## 6. End

Write nothing outside `notes/sources/<d>/`, keep scripts and scratch files in
your run directory, and commit nothing. End your last message with how far
the search went: where you searched, and what you did not find.
