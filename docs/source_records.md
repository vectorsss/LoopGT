# Source records

Every result and every model lists what it cites as data: records that a
program can read and a person can open. The format is defined and checked
by `loopgt/records/sources.py`.

## Where

One file per unit, beside the unit, never one shared file:

| Unit | File | Written by | Checked by |
|---|---|---|---|
| result | `results/<id>/sources.json` | the Researcher | the Reviewer |
| model | `domains/<d>/sources.json` | the Modeler | the Setup Reviewer |
| challenge | `domains/<d>/challenges/<question>/sources.json` | the Modeler | the Setup Reviewer |

The file is not part of the claim unit, the Setup unit or the challenge, so a
seal does not cover it. No PDF of a source enters the repository: a record
links to the text. The one PDF that the repository holds is that of a paper
that the project wrote, `loopgt_research_papers/<paper>/paper.pdf`
(`docs/agents.md`, "A paper about results").

A challenge's sources are those that its baselines, its citations and its
calibration cite, in the form of a model's records, without `uses`. What its
review could not read in full, the review lists in its section "Unverified
sources", and `auto-challenge` keeps that list when it seals the challenge,
in `domains/<d>/challenges/<question>/unverified.json`:
`{"unverified_sources": [...]}`, one citation per source. A challenge sealed
before challenges had records gets both files from
`python -m loopgt challenge-sources <d> [<question>...]`: one run of the
Setup Reviewer per challenge writes them from the challenge, its calibration
and its reviews, without a search, and `read` there says how far the reviews
read the text. The Modeler of `auto-challenge` writes the records when it
drafts a challenge, and in a revision round of a draft that has none, so a
draft older than records gets them before its seal. One sealed with its list
and without records gets them from `challenge-sources` too, and the list
stays as it is. Under the strict rules a draft of a challenge may add its
`sources.json`, never the list, and no pull request changes either file of a
challenge that the base has (`ci/gate/challenge_drafts.py`).

A result's sources are those that its own files cite: `claim.md`,
`evidence.md`, `response.md`, `summary.md` and `unverified_sources`. What
only a review cites, for example in `review_literature.md`, stays there.

## Format

```json
{
  "sources": [
    {
      "authors": ["B. Hao", "C. Michini"],
      "title": "Price of Anarchy in Paving Matroid Congestion Games",
      "venue": "Optimization Online preprint",
      "year": 2023,
      "doi": null,
      "arxiv": null,
      "links": ["https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf"],
      "read": "full",
      "uses": [
        {"role": "lower_bound", "place": "Theorem 1.1", "value": "13/9",
         "improved_to": "> 59/40"},
        {"role": "poses_question", "place": "Section 6", "value": null}
      ]
    }
  ]
}
```

Every field is there, except for the optional ones, and no other field is
allowed. Text is one line.

| Field | Content | May be empty |
|---|---|---|
| `authors` | the names, in the order of the text | no |
| `title` | the title | no |
| `venue` | journal, proceedings, series, university or publisher, with volume and pages | no |
| `year` | the year, as a number | no |
| `doi` | the DOI alone, without a URL | `null` if it has none |
| `arxiv` | the arXiv id alone, with the version if it matters | `null` if it has none |
| `links` | where the text can be read: an open copy first, if there is one; otherwise the publisher's page | no |
| `read` | how far the writer of the record read the text (below) | no |
| `note` | free text, for example which version was read | leave it out |
| `full_names` | the full name of each author, in the order of `authors`, as the text or the Crossref record of its DOI prints it; `null` for an author whose full name neither confirms | leave it out |
| `uses` | results only: what the source is to the result (below) | see below |

Open every DOI, arXiv id and link before you write it down. Never write one
from memory, and never a full name either: an entry of `full_names` is the
name as the text or the Crossref record of the DOI prints it, or `null`. The
check compares each name with its author: the list has one entry per author,
and a name ends with the author's surname and starts with the author's
initial.

### One record, one text

A preprint and the published version are one record if you cite them as the
same text; say in `note` which one you read. They are two records if the
difference matters. It does if one was read and the other is listed in
`unverified_sources`: the record of the published version then has its DOI
and says that it was not read, and the record of the preprint has none.

No two records of a file have the same DOI or arXiv id.

### How far it was read

| `read` | Meaning |
|---|---|
| `full` | the text itself, as far as the result or the model uses it and looking for what it might contain beyond that |
| `abstract` | the abstract only |
| `quoted` | not the text, but what another paper quotes or reports of it; `note` says which |
| `none` | nothing of it: known by its title or a citation only |

It is what the writer of the record read: the Researcher or the Modeler.
What the Reviewer read stands in the review.

### What a source is to a result

`uses` lists what the source is to the result, each with the place in the
source (theorem, section, page) and the value where there is one.

| `role` | The source |
|---|---|
| `model` | is the source of the model |
| `upper_bound` | proves an upper bound on the quantity of the result, or on the same quantity for a class that contains or resembles it |
| `lower_bound` | proves a lower bound, likewise |
| `poses_question` | poses the question that the result answers |
| `construction` | contains a construction that the result uses |
| `contains_result` | already contains the result, or a part of it; `value` says which part |

A bound has a `value`, a number or a formula: `"17/7"`,
`"(5N-2)/(2N+1)"`. So does `contains_result`: in a few words, what of the
result the source already contains, so that a reader sees what the result
adds to it, such as `"the interior case with three players"`, or the
value it states, `"(5N+1)/(2N+2)"`. Elsewhere `value` is `null` if there is
none. A source that is none of these has an empty list
and a `note` that says why it is cited.

Two optional fields of a use say what the result does with it. Each is left
out where it does not apply.

| Field | In a use with the role | Content |
|---|---|---|
| `improved_to` | `lower_bound` or `upper_bound` | the bound that the result proves in place of `value`, such as `"> 59/40"`. Only if the result improves that bound |
| `answered` | `poses_question` | `full` or `part`: how much of the question the result answers. Only if it answers the question |

A bound is improved only if the result's bound is about the quantity of that
place. The same role, place and value occurs once, with or without these
fields.

## The title of a result

`title` in `result.json` is the heading under which the result is shown: one
line of at most 90 characters, with no final period. It is optional; the id
stands in for it. The Researcher writes it with the claim, and it claims no
more than the theorem proves.

## Unverified sources

`unverified_sources` in `result.json` is what the Reviewer of record could
not read in full, whatever a record says. The Researcher starts it with what
it could not read itself. When the review is recorded, it becomes exactly the
review's list: an entry of the Researcher, or of an earlier round, that this
Reviewer read is dropped. Every entry matches a record. The check looks for
it by

1.  the first DOI in the entry, if it has one; otherwise
2.  the first arXiv id in the entry, if it has one; otherwise
3.  the record's title and the last name of one of its authors, both in the
    entry.

The Reviewer may list a source that has no record. It gives the record in
its review, under "Source records" (`agents/roles/reviewer.md`).
`auto-research` appends it to `sources.json` in the review commit, where the
file may only gain such records at the end. A source that the Reviewer could
not read in full is in `unverified_sources` also if its record says `full`:
with an outside contributor, the word of the record's writer is what is not
trusted. So the check does not compare an entry with `read`.

## Rechecking

What a Reviewer could not read in full stays unverified until someone reads
it. Once a person has the texts, `recheck` has them read
(`loopgt/pipelines/recheck.py`):

```bash
python -m loopgt recheck <d>                         # the list
python -m loopgt recheck <d> --papers ~/Downloads    # find the files by content
python -m loopgt recheck <d> --deliver pr            # recheck, in a pull request
```

1.  It lists, for each result and each challenge of the domain, the record
    of each source that its list of unverified sources names, and the
    records of the model whose `read` is not `full`. Each has a file in `notes/sources/<d>/`, named by
    the surnames of its first two authors and its year,
    `smith-jones-2010.pdf`; a source that two units want has one file.
2.  With `--papers <dir>`, it reads the first two pages of each PDF in the
    folder with `pdftotext`, from Poppler (`brew install poppler`,
    `apt install poppler-utils`), and copies a PDF that shows exactly one
    wanted source, by its DOI, its arXiv id, or its title with an author's
    surname, to that source's file. A PDF that shows none, or more than one,
    is listed and left alone. Without `--papers` it takes the files where
    the list puts them.
3.  Each unit with a text there is read, in place, by its reviewing role:
    the Reviewer for a result, the Setup Reviewer for the model and for a
    challenge. It checks every statement of the unit that rests on those
    sources, a challenge's baselines among them, and writes one file,
    `results/<id>/review_recheck.md`, `domains/<d>/setup_recheck_agent.md`
    or `domains/<d>/challenges/<question>/recheck_review_agent.md`. The task
    numbers the sources, and the file ends with three lines:

    ```
    READ: 1, 2
    FINDING: NONE | WORDING | CONTENT
    RECHECK: CONSISTENT | INCONSISTENT
    ```

    `READ` gives the numbers of the sources read in full. `FINDING` says
    what a text contradicts: nothing; prose alone, which no Lean statement
    or definition, no baseline or bound and not the grade rests on; or
    more. `CONSISTENT` goes with `NONE`. A run that changes any other file
    is refused; a file that ends otherwise gets one short run of the same
    role that mends its end alone, from what the file says.
4.  A result, or a challenge, loses from its list the entries that the
    recheck read in full, whatever its verdict: they were read. Its runs
    join the unit's record of runs. `read` stays, since it is what the
    record's writer read, and nothing sealed changes. An `INCONSISTENT`
    recheck is for the owner. A result whose finding is `WORDING` can have
    its prose corrected without unsealing it, `correct <id>`
    (`docs/review_modes.md`, "Corrections"); otherwise the owner decides
    whether the unit is unsealed and revised.
5.  One unit at a time: a unit whose recheck is refused is reported, and
    the others go on and are delivered. Each recheck that passes is kept
    with its run, `runs/<run id>/recheck.json`, under a digest of its task,
    the texts and the unit's files. Run again in the same work tree, once
    it is clean, `recheck` takes the kept recheck of a unit whose digest
    has not changed, and starts no agent for it.
6.  With `--deliver`, the rechecks of results go into one pull request and
    those of the model and the challenges into another, since a pull
    request that touches a result changes no challenge.

The report of a paper (`auto-paper`) lists, under "Needs a person", the
texts that no agent could read in full, each with its file, and the
`recheck` command that has them read. A result's page on the site shows its
last recheck, with its verdict and finding, in its history and beside its
seal, and marks each source that a recheck read in full, whatever its
record's `read` says of whoever wrote it. A model's page, and the page of
the question of a challenge, show their last recheck too: its verdict and
finding, how many texts it read in full, its day and its file.

The sources of surveys have no records, so they are not rechecked: a survey
only lists the open questions, and each challenge takes its baselines from
the literature itself, with records of its own.

## What is checked, and when

| Check | By |
|---|---|
| the fields are there and well formed; `improved_to` and `answered` stand only with their roles; each of `full_names` fits its author; every entry of `unverified_sources` matches a record; the form of `title` | `python -m loopgt status`, which CI and the gate run on every pull request |
| a new result or model has its file, and a file stays as long as its unit; no PDF enters the repository but that of a paper that the project wrote, under the owner's rules | the gate, `ci/gate/source_records.py`, for every author |
| the records are those of the texts they name; `improved_to`, `answered` and `title` say what the theorem proves | the Reviewer and the Setup Reviewer |

The records of a new unit are complete: no field is empty that must not be.
Changed records of a claim that is not sealed need a new review, like its
other files.

### Units that are already sealed

A maintainer's pull request may add records to a result or a model that is
already sealed or frozen, without a new review. Nobody else's may. Such a
pull request

*   changes nothing else about that result: no other file in
    `results/<id>/`, except for its `title` (below), not its claim unit and
    not its proof;
*   only adds: an earlier record stays, in its place, with every field that
    was not empty as it was. An empty field may be filled in, and new
    records go to the end. `improved_to`, `answered` and `full_names` count
    as empty while they are not there, and so does each `null` of
    `full_names`;
*   may leave a field empty that nobody could confirm. The gate lists it.

The `title` of a result counts as such a field too. A maintainer's pull
request may fill it in, beside the records or alone, if nothing else in
`result.json` changes. What is filled in, a title included, is fixed.
