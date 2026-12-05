# Binding Emission Constraints and the Core of Pollution Networks

This research package addresses [LoopGT question Q8](https://vectorsss.github.io/LoopGT/q/8.md)
and develops a multiple-receptor extension. It contains the Lean proof, English
manuscript sources, executable experiments and reported data. The reference model
is pinned to revision `897a7b417783816ad5ba3cf63daaea08dbf833ef`.

The package is a proposal for maintainer review. The upstream challenge's review
and calibration process determines how the proof can enter the official result
ledger. The mathematical extension uses the model and assumptions stated in the
manuscript, and its proofs and experiment code are supplied for review.

## Results and evidence

| Result | Evidence and scope |
| --- | --- |
| Q8 has an affirmative answer, including binding emission constraints | [proof/Proof.lean](proof/Proof.lean) proves the original challenge's `stmt`, including a binding-regime witness and existence of a constant feedback Nash equilibrium. [verify.py](verify.py) invokes the upstream checker. |
| Exact conditions for equality in the cost-submodularity inequality | Mathematical proof in [paper/model.tex](paper/model.tex) and exact enumeration in [experiments/common_stock](experiments/common_stock/README.md) and [experiments/network](experiments/network/README.md). |
| Active-source connectivity characterizes strict Shapley participation and gives core dimension n minus the number of components | Mathematical proof in [paper/geometry.tex](paper/geometry.tex), with costs, allocations and affine ranks computed independently in the network experiment. |
| Half the sum of crossing bilateral savings bounds a coalition's Shapley saving | Mathematical proof in [paper/geometry.tex](paper/geometry.tex), checked on every proper coalition in the network design. |
| A transport link creates positive margins that approach zero as the link weakens | Exact two-stock continuation experiment and direct optimization of stock paths in [experiments/spatial](experiments/spatial/README.md). |

The common-stock weak inequality also follows from Topkis's bounded
waste-treatment game. The manuscript explains the correspondence and attributes
the relevant general core and dimension results. The numerical designs use
illustrative parameters.

## Reproduce the paper and experiments

Run the following commands from the LoopGT repository root with Python 3.12.
The requirements record the versions used for the numerical optimizations and
figures. The exact enumeration programs use Python's standard library.

```shell
python -m pip install -r research/q8/requirements.txt
python -B research/q8/reproduce.py --paper
```

The runner checks the rational examples, regenerates every reported CSV and both
vector figures, and compiles the manuscript twice with pdfLaTeX. The generated
paper is `research/q8/paper/build/pollution-networks.pdf`. To run just the
experiments and figures, omit `--paper`.

The LaTeX build uses Latin Modern, microtype, the AMS packages, booktabs,
graphicx, enumitem, geometry, xcolor and hyperref. Manuscript citations and their
source links are in [paper/references.tex](paper/references.tex). Generated PDFs
are locally ignored in accordance with the upstream contribution policy.

## Check the original theorem

Use elan to obtain the Lean version pinned by this checkout. Run these commands
from the LoopGT repository root.

```shell
lake exe cache get
python research/q8/verify.py --ref 897a7b417783816ad5ba3cf63daaea08dbf833ef
```

The verifier checks the frozen-file baseline, builds the original model and
challenge, compiles [proof/Proof.lean](proof/Proof.lean), and asks the upstream
`AuditCheck.lean` program to check `solution` against the published `stmt`.
It requires the expected statement module, a `checked` audit result, and only
`propext`, `Classical.choice` and `Quot.sound` as axioms. The expected toolchain
is Lean 4.36.0 with mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The formal verification target is the original shared-stock Q8 statement.
The equality classification and network extension are established by the
manuscript's mathematical proofs and the supplied computational checks.
The package has an explicit verifier because upstream CI selects its registered
Lean modules by path. Run this command when reviewing the supplementary proof.

## Reported experiment totals

| Design | Recorded observations |
| --- | --- |
| Shared-stock thresholds | 4,995 cap profiles, 4,452,603 incomparable pairs, and 232,806 proper-coalition Shapley constraints. |
| Four-player networks | 65,536 games, 3,604,480 incomparable pairs, 917,504 proper-coalition constraints, and exact rank calculations in all games. |
| Network outcomes | 31,162 games have every proper-coalition constraint strict. 1,593 games have every incomparable-pair inequality strict. |
| Two-stock bridge | Nine rational bridge strengths and 18 exact block-margin formula comparisons. |
| Direct stock optimization | 270 optimizations, including 162 with zero and positive member emissions together. All satisfy the numerical tolerances documented in the experiment protocol. |

Detailed parameters, units, arithmetic and output-column definitions are in the
three experiment READMEs. All code, data and manuscript text in this package are
in English. The manuscript and code were prepared with AI assistance.
