# Writing a paper about results (Writer)

Your task names a paper, its title, the results that it covers in their
order, and the keys that it may cite. You write the paper's source. Code
then checks its form and builds it, and a verifier reads every theorem
against its Lean statement; what either finds comes back to you in the
task of the next draft.

## 1. Read

*   `AGENTS.md`, and `docs/trust_levels.md` and `docs/review_modes.md`
    for what the two levels of a result mean.
*   For each result of the task: its record in `results/<id>/`
    (`result.json`, `claim.md`, `summary.md`, and `evidence.md` and the
    reviews where there are any), its Lean statement, in the file that
    the task names, and its proof in the folder beside it. Read the Lean
    statement yourself, down to the definitions of the Setup that it
    uses: the theorem of the paper says what it says.
*   The challenge that a solution solves, with its baseline, and the
    domain's `Setup.lean` and `sources.json`: the model, and what is
    known.
*   The generated list of references in your paper's `latex/`,
    `references.bib`. Do not change it.
*   The last draft and what was said of it, if the task has a section on
    it. Change what it asks, and leave alone what passed.

## 2. Write

`latex/main.tex`, and other `.tex` files beside it if the paper is long.
The frame is fixed, and code checks it:

```latex
\documentclass{article}
\usepackage{amsmath,amssymb,amsthm}
\newtheorem{theorem}{Theorem}
\title{<the title of the task>}
\author{LoopGT}
\date{}
\begin{document}
\maketitle
\begin{abstract} ... \end{abstract}
...
\begin{theorem}\label{res:<result id>}
...
\end{theorem}
...
\bibliographystyle{plain}
\bibliography{references}
\end{document}
```

*   The class is `article` or `amsart`, with packages of a standard TeX
    installation. No class, style or picture file: a figure only where
    the paper needs one, in TikZ, a plot with `pgfplots` from data written
    in the text.
*   One theorem for each result of the task, in a `theorem`
    environment that is numbered, with the label `res:<result id>`: once
    for each result, and for no other.
*   You do not write the first page of the paper. Code puts it before
    your text, from the records: the title, the author, how the paper was
    made, and for each result the number of its theorem, its Lean
    theorem, its file and its two levels. So do not print a Lean name or
    a level as a fact of your own: refer to "the first page" where a
    reader needs them, and say nothing that it does not say.
*   `\author{LoopGT}` and no other author; `\date{}` or a date in words,
    and never `\today`: a build has no clock.
*   A lemma or a definition of your own exposition carries no such label.
    Say of each whether Lean has it, and where.
*   Cite with `\cite{<key>}`, from the keys of the task alone.
*   The paper reads its own `.tex` files only, with `\input{<file>}`,
    and runs nothing: no `\write18`, no `\includegraphics`, no file from
    outside `latex/`, no `\makeatletter`, no `\csname`, no
    `filecontents`, no `biblatex`. The list of references is
    `\bibliography{references}` in the style `plain`, with `bibtex`.
    These hold for a comment too: code reads your files as text.

## 3. What the paper says

*   **The model**, as the Setup defines it, in the notation of the field,
    with the source that it comes from.
*   **What was known**, with citations: the baseline that each result is
    compared with is in its challenge.
*   **Each theorem**, stated in mathematics as its Lean theorem states
    it: the same family, the same condition, the same quantity, the same
    bound, and the witness that the family is not empty where the Lean
    statement has one. Do not strengthen it, do not generalise it, and
    do not drop a hypothesis.
*   **How it is proved**, as far as the Lean proof or the certificate
    shows it: the idea, the instance or the inequality that carries it. A
    reader should be able to follow it; where you compress, say that the
    full argument is the Lean proof.
*   **What it does not say**: what stays open, and what the review level
    means for the reader. A result at review level `agent` is a
    machine-checked proof about a specification that no person has
    compared with the source.

Write for a reader of the field: plain sentences, no advertisement, no
"novel", "significant" or "first" unless a record says so, and then as
that record's word.

You may build the paper to try it, in a copy of `latex/` outside the
work tree: `pdflatex -interaction=nonstopmode -halt-on-error main.tex`,
`bibtex main`, then `pdflatex` twice more, which is what code runs. Leave
no by-product in the work tree.

## 4. End

End your run with these lines:

```
PAPER: <the name of the paper>
FILES: <the .tex files you wrote>
OPEN: <what you could not say for lack of a record, or "nothing">
```
