# Reproducing the checks

**AI-generated research draft · No author listed · Not peer reviewed**

Run commands from the repository root. The proof replay, source build and finite tests answer different questions. The [English paper](output/pdf/paper-en.pdf) and [Chinese paper](output/pdf/paper-zh.pdf) give the mathematical argument for the word-operation bound in Section 8.

## 1. Replay without downloading Mathlib

Use Python 3.10+ and the Lean 4.36.0 toolchain pinned in [lean-toolchain](lean-toolchain). Put the toolchain's binary directory on PATH or supply `--bin /path/to/lean/bin` to the script. The default replay needs `lean`, `leanchecker` and `nanoda_bin`. The kernel-only variant omits Nanoda.

```sh
python verification/check.py
python verification/check.py --kernel-only
```

The script decompresses [the proof export](verification/proof.export.gz) in a temporary directory and runs the Lean kernel checker. The second checker, Nanoda, rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`. The checked declaration names and the policy are in [check.py](verification/check.py). Underscores in the printed statements suppress the display of proof bodies. The export contains the proof terms.

For this revision, Nanoda 0.4.17 checked 9,538 declarations including dependencies. The uncompressed export has SHA-256 digest `e3516aabbca94a2d26694b9e70386ded6cb6454b4b4bf64829104d32379f9cc3`.

A successful replay checks the exported declarations. To see how the terms relate to the source, build a new export as described below. To see how the statements relate to the problem, start with [the matrix definition](D2/Matrix.lean) and [the Mathlib translation](Review/MathlibAudit.lean).

## 2. Rebuild from Lean source

The [Lake project](lakefile.toml) pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With elan and Lake installed, fetch dependencies and the Mathlib cache, then build the two libraries.

```sh
lake update
lake exe cache get
lake build
lake env lean tests/Examples.lean
```

For an isolated source check using the cached dependencies, run

```sh
lake env python verification/check.py --build --compare
```

This path recompiles all project modules from source in a fresh directory, uses `leanexport` to export the selected declarations and checks that export. The optional `--compare` also runs [the matrix comparison](tests/Compare.lean). It compares the executable Boolean procedure with direct enumeration over every Boolean matrix of orders zero through four, including malformed graphs. The three columns are matrix count, accepted count and discrepancy count.

An existing matching toolchain and package cache also work without fetching dependencies again.

```sh
python verification/check.py --build --bin /path/to/lean/bin --packages /path/to/.lake/packages --compare
```

Use `--save rebuilt.export.gz` with `--build` to retain a new export. The [recorded build](verification/build.txt) includes source digests, theorem types, axiom checks, the digest of the uncompressed export, checker output and example results. Private declaration names and toolchain details may affect export hashes.

### Which bound is being checked?

The base development in [D2](D2/) first proves a weaker bound using a contraction factor of $3/4$ for the small-set branch. [TimeAudit](Review/TimeAudit.lean) sharpens that factor to $1/2$ for the same recursion. The paper uses the sharper result. For every valid nonempty input the full search has fewer than

$$
2(2n)^{78}(n+1)^{30}
$$

nodes. The empty graph is covered by the Boolean correctness theorem. For exact diameter two, [the strict entry point](Review/ExactLanguage.lean) additionally asks for a missing edge between distinct vertices.

The Lean executable checks binary trials with a finite relation. The paper uses 2-SAT. [PaperCheck](Review/PaperCheck.lean) relates the trial to the binary clauses and covers empty-domain rejection, early success and returned colourings at the level of search rules. It does not verify the Python implementation or machine-level running time.

## 3. Test the Python implementation

The reference solver and the first two checks below require only the standard library.

```sh
python solver/d2color.py tests/cycle5.json
python tests/partial.py
python tests/overlap.py
```

For the SAT-based cross-checks, install the pinned test dependencies in a separate Python environment. The recorded run used Python 3.13.13.

```sh
python -m pip install -r tests/requirements.txt
python tests/targeted.py
python tests/exhaustive.py --max-n 9 --jobs 4
```

| Record | Coverage |
| --- | --- |
| [Partial assignments](verification/partial.txt) | 383,765 partial assignments on 401 labelled admissible graphs through order five, plus a 152-vertex example in which ten large-branch assignments fail before success |
| [Overlapping chains](verification/overlap.txt) | Two 30-vertex instances, the Mycielski graph of the five-cycle and a Petersen graph example showing why a four-vertex variant would fail |
| [Targeted checks](verification/targeted.txt) | 2,048 seeded random instances, 4,000 binary-list tests, three triangle-free examples and a 152-vertex example exercising the 16-set rule |
| [Exhaustive comparison](verification/exhaustive.txt) | One representative per admissible graph isomorphism class through order nine, including the empty graph. Of 96,133 graphs, 11,670 were colourable and 84,463 were not. No discrepancies were found. |

Finite comparisons can reveal implementation errors. They give no guarantee about larger inputs.

## 4. Rebuild the manuscripts

Use XeLaTeX with ctex, Fandol, TeX Gyre, Latin Modern and Unicode Math. The two figure PDFs are included. To regenerate them, run `python paper/figures.py` with ReportLab installed. The recorded figures used ReportLab 5.1.3.

```sh
cd paper
xelatex -no-shell-escape -halt-on-error -output-directory=../output/pdf paper-en.tex
xelatex -no-shell-escape -halt-on-error -output-directory=../output/pdf paper-en.tex
xelatex -no-shell-escape -halt-on-error -output-directory=../output/pdf paper-zh.tex
xelatex -no-shell-escape -halt-on-error -output-directory=../output/pdf paper-zh.tex
```

The second pass resolves the internal references. Both versions share the [layout](paper/style.tex), [diagram labels](paper/diagrams.tex) and [bibliography](paper/references.tex).

## Third-party material

The exported proof includes declarations from Lean and Mathlib. See the [Lean notice](notices/Lean-LICENSE.txt) and [Mathlib notice](notices/Mathlib-LICENSE.txt). These notices apply to their respective third-party components.
