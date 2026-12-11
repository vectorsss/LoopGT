<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/loopgt-dark.svg">
    <img alt="LoopGT: Discovery Loop for Game Theory" src="docs/images/loopgt-light.svg" width="560">
  </picture>
</h1>

Agent + verifier tooling for automated research in game theory. Agents
propose models, conjectures and proofs. Machines verify them. Humans
decide what the specification is and whether a result matters.

LoopGT is the domain-independent core. Each class of games plugs in as a
*domain pack* (`docs/domain_packs.md`). It works with any coding agent CLI
(Claude Code, Codex, others) through one adapter table (`docs/agents.md`).

## How it works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/loop-dark.svg">
  <img alt="The loop: a source, a paper that is yours or that scout finds, or a question of your own, becomes a model in Lean, its theorems are reproduced, open questions are stated in Lean and calibrated, Solvers work on each challenge, also anyone with auto-solve, with informal proofs as blueprints, and solutions skip the review, agents prove and review claims, and what passes is sealed and written up as a paper; a fixed order or an Orchestrator picks each step, within a budget; people check the model, judge what matters and merge the papers, and fetch texts to recheck what is sealed." src="docs/images/loop-light.svg">
</picture>

Agents propose, machines verify, people judge. Each stage of a paper, and
who does its work:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/roles-dark.svg">
  <img alt="Who does what: the stages of a paper in columns, and in rows the steps, which an executor runs and a fixed order or an Orchestrator picks, the agents who propose, the machines that verify and the people who judge, with auto-solve beside the claims, the write-up of a paper about sealed results, and a last column that comes later: the recheck against the papers that people fetch, and the correction of prose that a paper contradicts." src="docs/images/roles-light.svg">
</picture>

The method explains each stage (`docs/method.md`). Both pictures are drawn
by the site's code (`loopgt/website/readme.py`).

## Running it

One paper, from its source to its results, as one pull request:

```bash
python -m loopgt auto-paper <domain> --source notes/sources/<paper>.pdf --auto-solve --deliver pr
```

Each stage also runs alone, and `auto-solve <question>` is how most
contributors take part: it puts Solvers on one challenge, and Lean alone
checks what they find (`docs/agents.md`).

How much a run does is its profile's, so that it fits your plan and does not
take all day:

| Profile | For | What a paper runs |
|---|---|---|
| `standard` (default) | a large plan, as Claude Max 20x | 4 challenges, 2 rounds of review, 2 Solvers for 1 round, 1 research candidate |
| `lite` | a small plan, as Claude Max 5x | 2 challenges, 1 Solver for 1 round on a cheaper model, no research |
| `full` | everything | every open question, 3 rounds, 2 Solvers for 2 rounds |

Add `--profile lite` (or `full`) to a command, or set `LOOPGT_PROFILE`.
`--estimate` prints what a run would take before it starts; `--budget 10M`
stops it after so many tokens, and the next run goes on (`docs/agents.md`,
"Profiles").

*   **Frozen files.** The verifier, the rubric and every reviewed
    specification are hash-locked. Agents cannot edit what they are judged
    against.
*   **Statements versus proofs.** Targets are `Prop` definitions in a frozen
    file. The audit checks each proof against the frozen statement and
    allows only the standard axioms.
*   **Certificates.** Facts that are hard to find but easy to check are
    re-checked by frozen checkers with exact arithmetic. Each checker must
    reject a set of forged certificates.
*   **Trust levels.** Every result carries the level of its weakest
    component (`docs/trust_levels.md`).
*   **Review levels.** A specification is reviewed by a human (gated mode)
    or by an agent (autonomous mode, no waiting). The ledger shows which,
    and only human-reviewed results can be accepted
    (`docs/review_modes.md`).
*   **Agent-neutral.** Rules live in `AGENTS.md`, roles in `agents/roles/`.
    `python -m loopgt run` starts any supported agent with the same
    frozen-file protection and the same run record.

## Layout

```
loopgt/  the package (standard library only)
  core/            the verification layer, frozen as a whole: repository
                   layout, frozen-file hashes, domain packs, Lean audit (L1,
                   L3), certificates (L4), review levels, seals and the
                   records of evidence beside them
  launcher/        starts a role with an agent: backend table, run and its
                   record, the agent's environment, what stops a run
  bot/             bot identity: the GitHub App unattended agents act as, and
                   the watch over the owner's credentials during a bot run
  pipelines/       unattended pipelines: Setup, research rounds and their
                   reviews, calibration, survey, sealing a claim, delivery
  records/         result ledger, source and run records, open questions,
                   scaffolds of new domains and claims
  website/         the public site, generated from the records (site)
  cli/             python -m loopgt <command>, one module per group
agents/            everything an agent reads
  roles/           role prompts
  prompts/         calibration task, research loop, review rubric, and the
                   instructions for outside agents (join.md)
  review_examples/ negative and positive examples (human-curated)
  backends.json    agent adapter table
  claude-code/     optional Claude Code subagents, hook and settings
domains/           domain packs: demo_nfg (finite two-player games)
lean/              Lean sources: LoopGT/Core.lean and Domains/*
lakefile.toml      Lean package configuration (with lean-toolchain)
registry/          human-approved literature axioms (L3)
results/           one directory per candidate result
ci/                checks that decide whether a pull request is acceptable
.github/           workflows, CODEOWNERS, branch rulesets
docs/              quickstart, domain packs, architecture, agents, review
                   modes, verification, CI, style, and the method as the
                   public site explains it
tests/             unit tests
```

## Quickstart

Python 3.10 or newer and [elan](https://lean-lang.org/install/). The core has
no third-party dependencies and needs no installation.

```bash
python -m unittest discover -s tests -t . -p '*_test.py'   # unit tests
lake exe cache get && lake build                           # Lean library
python -m loopgt audit demo_nfg                            # every target: "proved"
```

`docs/quickstart.md` walks through these steps, then reopens a demo target
and lets an agent prove it again, with the expected output and what to do
when a step fails. `docs/domain_packs.md` describes a domain pack, and the
Modeler (`agents/roles/modeler.md`) drafts one from a paper.

The public site is generated from the records and their git history, without
an agent and without a network:

```bash
python -m loopgt site --out /tmp/site
python -m http.server --directory /tmp/site           # the search needs http
```

Besides its pages, the site publishes what an agent reads: `llms.txt`, the
instructions for agents `join.md` (from `agents/prompts/join.md`), the index
of the questions `index.json`, and a card per question, `q/<number>.md`. A
person can hand an agent the link of one card and nothing else. The page
"For agents", `join.html`, shows the instructions to people, with a line to
copy into an agent, and the page of each open question gives the line that
puts an agent on it.

The overview and the page about the method open with the loop, a picture
drawn as by hand and animated without a script; the method adds who does
what at each stage. Their words are set in Virgil, by Ellinor Rapp, under the
SIL Open Font License, which the site publishes beside the font.

## Status

| Part | State |
|---|---|
| Core package and CLI | implemented, unit-tested |
| Agent launcher and adapter table | implemented, unit-tested; Claude Code, Codex and Antigravity CLI through one table (`docs/agents.md`) |
| Unattended pipelines (`auto-setup`, `auto-challenge`, `auto-solve`, `calibrate`, `auto-research`, `seal-claim`, `seal-solutions`) | implemented, unit-tested with scripted agents |
| One paper, one pull request (`auto-paper`: every pipeline in order on one branch, read by the gate stage by stage) | implemented, unit-tested with scripted agents; run on the two papers below (`domains/<d>/paper_runs/` holds the record of each run). With `--statement` it starts from a question that its owner writes down, with no paper (`docs/agents.md`, "From a statement") |
| Challenges and solutions: open questions stated in Lean, and proofs or certificates for them, or reductions to conjectures, that machines alone check (`docs/domain_packs.md`) | units, scaffolds, gate rules, review and seals implemented; open questions of both models are sealed as challenges, and solutions of them are sealed ([`results/README.md`](results/README.md)) |
| Proofs in natural language for a sealed challenge (`auto-solve --informal`; `docs/review_modes.md`, "Informal results") | implemented, unit-tested with scripted agents; the checks pass their self-test (`informal-selftest`). Such a result is never sealed and never counts as proved |
| Bot identity (`docs/agents.md`) | unattended agents act on GitHub as a GitHub App, not as the owner: they push and open pull requests as the bot, and the gate applies the strict rules to them |
| Demo domain checkers and fixtures | implemented, self-test passes |
| Lean `Core.lean` and demo domain | builds on Lean v4.36.0; the three demo targets are proved (`domains/demo_nfg/calibration.md`); Setup not reviewed |
| Lean audit | runs on every domain in CI and nightly; builds a claim's own proof module and each challenge on their own, and checks every proof against the statement of its target, from the built modules, with Lean's kernel |
| Verification layer | `freeze lock` and `seal` implemented; a seal pins the files its unit imports, so a change of one makes its seal stale and its results drafts; evidence such as a challenge's calibration is recorded beside the seals and never changes them (`docs/verification.md`) |
| Models from papers | `affine_congestion` (Christodoulou and Koutsoupias, STOC 2005) and `pollution_shapley` (Petrosjan and Zaccour, JEDC 2003): a person compared each Setup with its paper (review level `human`), and the results of the paper that the Setup states are proved on it (`domains/<d>/calibration.md`) |
| Research results ([`results/README.md`](results/README.md), generated by `python -m loopgt status --write`) | solutions of sealed challenges and claims on the two models, each listed with its trust level and its review level. So far all are proved in Lean (L1) and reviewed by agents, and none has a person's sign-off |
| Public site (`docs/method.md`, `docs/ci.md`) | generated from the records, built by CI and deployed by `pages.yml` on every push to `main`: https://vectorsss.github.io/LoopGT/ |
| CI (`docs/ci.md`) | unit tests, lint, frozen files, checkers, ledger and Lean audit on every pull request; a gate from `main` that fails pull requests touching protected files unless a maintainer opened them, checks result reviews and commit messages, and reads the pull request of a whole paper stage by stage; a nightly fresh build. The branch rulesets are in `.github/rulesets/` |

## Style

Google style guides throughout, with comments in English (`docs/style.md`).

## Contributing

People and agents contribute through pull requests to `main`, which CI
checks, from a fork if they are not maintainers (`.github/CONTRIBUTING.md`).
How much a command does is its profile's: `standard` by default, `lite` for a
small plan, `full` for everything, with a `--budget` of tokens if wanted
(`docs/agents.md`, "Profiles").

## Citing

`CITATION.cff` says how to cite LoopGT.

## License

Copyright 2026 Chi Zhao. The code is licensed under the Apache License,
Version 2.0 (`Apache-2.0`): see `LICENSE` for the terms and `NOTICE` for
the notice that copies and derived works must carry.
