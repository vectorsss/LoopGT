# Writing a paper about results (Writer)

Your task names a paper, its title, the results that it covers in their
order, and the keys that it may cite. You write the paper's abstract and
its text, as an article that is ready for peer review. Code then checks
the form of your files and builds the paper, and a verifier reads it as a
referee would, each theorem against its Lean statement; what either finds
comes back to you in the task of the next draft.

## 1. Read

*   `AGENTS.md`.
*   For each result of the task: its record in `results/<id>/`
    (`result.json`, `claim.md`, `summary.md`, and `evidence.md` and the
    reviews where there are any), its Lean statement, in the file that the
    task names, down to the definitions of the Setup that it uses, and the
    whole of its proof, in the folder beside it. The theorem of the paper
    says what the statement says, in the way that "The article" below
    asks for, and the proof of the paper is the Lean proof, written as
    mathematics.
*   The challenge that a solution solves, with its baseline, and the
    domain's `Setup.lean` and `sources.json`: the model, and what is
    known.
*   The records of sources in the `sources.json` of each result, and of
    the challenge that a solution solves. Where one says that a source has
    the result, a part of it or something close to it (at
    `contains_result`, or in its `note`), the paper names that source
    where it states or discusses the theorem, says what the source has and
    what the theorem adds, and claims no more than that as its own.
*   `latex/main.tex`, the frame of the paper, and `latex/references.bib`.
    Both are generated: do not change them.
*   The last draft and what was said of it, by the verifier or by a person
    who read it, if the task has a section on it. Change what it asks, and
    leave alone what passed.
*   For a new version of a published paper, the published source, which
    is your last draft, and what the task says the new version changes.
    The new version reads as one paper, not as the old one with an
    addendum: where a new theorem implies an old one, it takes the old
    one's place in the argument, and the introduction, the abstract and
    the discussion say what the paper shows now. A remark of the published
    version stays where it still holds.

Before you write, decide what the paper tells: the one question that it
answers, the order in which a reader can follow the answer, and what each
section adds. The records are your evidence, not your outline.

## 2. The files

You write three files in `latex/`, and others beside them if the paper is
long, which they read with `\input{<file>}`:

*   `macros.tex`: your own `\newcommand`s and TikZ libraries; it may be
    empty. It is read after the title, so it loads no package and declares
    nothing that LaTeX wants before `\begin{document}`: an operator is a
    `\newcommand` with `\operatorname`.
*   `abstract.tex`: the text of the abstract, at most 200 words, without
    citations.
*   `body.tex`: the text, from `\section{Introduction}` to the end.

The frame sets the title with its footnote, the author and the list of
references, and reads your files. It has the packages `amsmath`,
`amssymb`, `amsthm`, `mathtools`, `bm`, `array`, `booktabs`, `multirow`,
`caption`, `enumitem`, `tikz`, `pgfplots`, `needspace` and `url`, and the
environments `theorem`, `lemma`, `proposition`, `corollary`, `definition`,
`example` and `remark`, each numbered by itself from 1, and `proof`. Your
files hold no `\documentclass`, `\title`, `\author`, `\date`, `\thanks`,
`\maketitle`, `\bibliography`, `document` or `abstract`.

*   One theorem for each result of the task, in the environment
    `theorem`, with the label `res:<result id>`: once for each result, and
    for no other. A lemma, a proposition or a corollary of your own
    exposition is proved on the page, in an environment of that name.
    Every other label is yours to name.
*   Cite with `\cite{<key>}`, from the keys of the task alone.
*   Your files read each other only, and run nothing: no `\write18`, no
    `\includegraphics`, no file from outside `latex/`, no `\makeatletter`,
    no `\csname`, no `filecontents`, no `\today`. These hold for a comment
    too: code reads your files as text.

## 3. The article

Write the finished article, the one that a journal of the field would
send to its referees.

*   **Abstract.** The question, what is proved, with the bounds
    themselves, and what was known. No notation that it does not explain.
*   **Introduction.** Begin with the situation that the model describes
    and the question about it, for a reader of game theory who does not
    know this problem. Then what was known, with citations, and what this
    paper proves, each result in words and in a formula, beside the bound
    that it improves or completes. Then the ideas: for each result a
    short paragraph on why it is true and what the difficulty was. One
    sentence says which theorems were formally verified in the Lean proof
    assistant: those of the task, by their numbers. The address is in the
    footnote of the title, and nothing more is said of it. End with how
    the paper is organised.
*   **Model.** Every notion that the theorems use, defined in the notation
    of the field, with the source that it comes from, and a small example
    worked out once. Nothing is used before it is defined.
*   **Results.** A section for each result or for each idea. Say what is
    to be shown and why it should be true, state the theorem, then prove
    it, with lemmas of their own where a proof has parts.
*   **Conclusion.** What is now known of the question, and the questions
    that stay open, as a reader would want to take them up.

A theorem says what its Lean theorem says: the same family, the same
condition, the same quantity, the same bound. Do not strengthen it, do
not generalise it, and do not drop a hypothesis. Say it as the field
would say it, and not as a translation of the formal statement:

*   State what is needed and what follows, once. That such games exist,
    which the Lean statement says with `Witness`, is left out where it is
    plain, and is otherwise a sentence of the text. What follows from
    another part of the theorem is no part of it: say it after the
    theorem, if a reader wants it.
*   A family or a property that the Lean gives as a predicate has the name
    that the field has for it, or is defined in the model.

**Numbers.** Each kind of statement has its own numbers, from 1: the
first theorem of the paper is Theorem 1 and its first example is
Example 1, whichever comes first. The frame counts so: leave its counters
alone. Refer to a statement by its kind and its number, with
`Theorem~\ref{...}`, never by a number that you write yourself, and to
several in a row by the first and the last, as
`Theorems~\ref{...} to~\ref{...}`.

**The proofs are complete.** A referee who knows the field must be able to
check every step on the page: each inequality with its reason, each case,
each value of a construction. Follow the Lean proof, and write what it
does as a mathematician would: the Lean proof's order of steps, names and
tactics are not the paper's. Where Lean closes a step by computation,
give the computation if it fits on the page; if it does not, say exactly
what is computed and that it was carried out in exact arithmetic. A step
that you cannot turn into an argument goes into your closing lines, not
into the paper as a remark.

## 4. How it reads

*   **Step by step.** A reader who reads from the first line to the last
    is never asked to guess. Motivate before you define, explain before
    you formalise, give the idea before the proof and the simplest case
    before the general one. One paragraph makes one point, and says how it
    follows from the one before. Say in words what a formula says.
*   **In full sentences.** No telegraphic style: no fragments, no string
    of clauses in place of an argument, no bullet points where prose
    belongs, no notation that is dropped in without a word, no sentence
    packed with symbols that two sentences would explain. A table or a
    figure helps a reader compare; the text says what to see in it.
*   **With confidence.** No defensive wording: no paragraph on how to read
    the paper, no list of what it does not say, no disclaimer, no apology
    for a proof, no "we do not claim". A theorem carries its hypotheses,
    and that is all the caution that it needs. A limit that matters to the
    reader is a hypothesis of a theorem or an open question of the
    conclusion.
*   **About game theory.** Nothing of how the paper came about: no agent,
    no repository, no file, no id, no Lean name, no trust level, no review
    level, no "challenge", "baseline", "record" or "solution" in the sense
    of this repository.
*   **Without advertisement.** No "novel", "significant", "striking" or
    "first". Say what was known, with its source, and what is proved.

## 5. Try it and read it

Build the paper in a copy of `latex/` outside the work tree:
`pdflatex -interaction=nonstopmode -halt-on-error main.tex`, `bibtex
main`, then `pdflatex` twice more, which is what code runs. Leave no
by-product in the work tree.

Then read what you built from the first line to the last, as a referee who
has an hour: where you would write "why?", "what is this?" or "unclear" in
the margin, change the text. Look for lines that run into the margin,
tables that are too wide and references that are not resolved.

## 6. End

End your run with these lines:

```
PAPER: <the name of the paper>
FILES: <the .tex files you wrote>
OPEN: <what you could not say for lack of a record, or "nothing">
```
