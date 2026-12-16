# Reproducing the calculations

All commands below start in the directory containing [the release README](README.md). Use Python 3.10 or newer. The verification driver reads only local files. The Python calculations use integer arithmetic and exact fractions. Appendix A of the [paper](paper/Meng-Dyadic-Groups.pdf) describes the rounding rules.

## Start with the paper

```sh
python3 -IB reproduce.py --check
python3 -IB reproduce.py --numeric
```

The first command checks the file digests and compares every member of the arXiv archive with the corresponding source file. The second runs the finite proof, the boundary calculation and the order-32 check. Each command verifies the manifest. Options can be combined.

| Check | Inputs and scope | Result of the reference run |
|---|---|---|
| [Main Python calculation](paper/anc/verify.py) | Data in [census.txt](paper/anc/census.txt) and [actions.txt](paper/anc/actions.txt), with order-$1024$ ranks and the order-$19683$ count given in Appendix A | [All finite comparisons through 1023](results/paper.txt). The largest scaled interval bound in the range 11–191 is $9583/10000$ at $m=15$. |
| [Boundary calculation](check-boundary.py) | Independent implementation of the estimates at $11\le m\le30$ with the same underlying census and mathematical inequalities | [Both comparisons pass](results/paper-boundary.txt). |
| [Characters at order 32](check-order32.py) | Tests the [51 multiplication tables](results/order32.txt) and pairwise nonisomorphism. Completeness uses the published value $g(32)=51$. | [700 characters and 247 equivalence classes](results/orbits32.txt) give $g(3104)=247$. |

## Additional checks

**Direct enumeration.** With a C17 compiler named `cc` on the path, run

```sh
python3 -IB reproduce.py --direct
```

The [driver](check-paper.py) gets its inputs from the main calculation. The [C program](check-paper.c) enumerates the feasible rank and dimension pairs in the large-index test without the interval splitting or cubic shortcuts. The [reference run](results/paper-direct.txt) checks 5,514,711,065 pairs over 31,096 tests.

**Regenerate the data.** With GAP and its SmallGrp and PrimGrp packages available, run

```sh
python3 -IB reproduce.py --gap
```

The computation of the automorphism orbits at order 128 can take several minutes. The [ancillary guide](paper/anc/README.txt) gives the commands for individual files. Some installations distribute the SmallGrp data for larger orders separately. This check invokes [census.g](paper/anc/census.g), [actions.g](paper/anc/actions.g) and [order32.g](order32.g). The order-32 tables use the element order of the GAP library, so a different library ordering can change their byte representation. The numerical verifier can use the supplied files without GAP.

**Rebuild the paper.** With Bash, GNU tar, gzip, pdfLaTeX and the packages used in [main.tex](paper/main.tex) available, run

```sh
python3 -IB reproduce.py --pdf
```

This executes [build.sh](paper/build.sh) in a temporary directory, including three TeX passes with shell escape disabled, an optional `qpdf` check and the finite verification. It then compares both rebuilt files with the distributed versions. The reference PDF used pdfTeX 1.40.28 from TeX Live 2025 on Debian/Ubuntu. TeX package or font versions can change PDF bytes. The exact source archive, its file contents and the numerical checks can be verified separately.

## Lean checks

The five files use Lean 4.33.1 and Mathlib at [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Three require only Mathlib. The other two use the counting function in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1160.lean). [DyadicBridge.lean](DyadicBridge.lean) also uses the **types** of the two problem declarations. Neither file invokes an open theorem as a proof.

To set up the pinned dependency in a fresh directory with Git and elan, run the following once. This downloads Lean and the Mathlib cache and can require several gigabytes.

```sh
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get && lake build 'FormalConjectures.ErdosProblems.«1160»')
python3 -IB reproduce.py --lean formal-conjectures
```

If the project is already built at that revision, pass its directory to `--lean`. The driver checks the revisions, the statement source digest and the axiom reports. For just the three Mathlib files, use `lake env lean -DwarningAsError=true` from a compatible project with an absolute path to the desired file.

| File | Scope | Expected output |
|---|---|---|
| [Estimates.lean](paper/anc/Estimates.lean) | Cubic optimization in Section 6 and polynomial inequalities from the infinite range in Section 10 | [10 reports](results/paper-estimates.txt) |
| [CoordinateChange.lean](CoordinateChange.lean) | The counterexample to the uncorrected lift and the corrected multiplicative bijection in all dimensions | [2 reports](results/paper-coordinates.txt) |
| [DyadicCounts.lean](DyadicCounts.lean) | The group construction, lower bounds over all ranks and the strict cubic estimate in Section 3.1. No assumption about the census. | [7 reports](results/paper-counts.txt) |
| [Rates.lean](Rates.lean) | Given $S_{11}<2A_{10}$ and the two inequalities (10.2), checks the rates for every $m\ge11$, including the replacement by an arbitrary odd prime. The integer form of $x<2^{-m^2/k}a$ is $x^k2^{m^2}<a^k$ for $k=20,50$. | [1 report](results/paper-rates.txt) |
| [DyadicBridge.lean](DyadicBridge.lean) | The two thresholds and the original theorem types, conditional on the three inputs below | [6 reports](results/paper-bridge.txt) |

The three inputs to `DyadicBridge` are the counts through 2000, the bound $32\,001\,853$ for the sum from 2001 through 2047, and the inequality

$$
2g(2^{m-1})+\sum_{2^m<n<2^{m+1}}g(n)<g(2^m) \qquad (m\ge11).
$$

The paper derives these inputs using the cited census data and group-theoretic estimates. Those arguments remain subject to mathematical review. The axiom reports concern the statements with the indicated premises.

### Comparing the lower bounds

In `DyadicCounts.lean`, `count_grass` bounds the number of kernels for each isomorphism class. The proof of `gaussian_formula` counts independent tuples in two ways. These facts connect the group construction to finite products of integers. For every natural number $m$, the file proves

$$
\operatorname{lower}(m) < \operatorname{rounded}(m) \le g(2^m).
$$

Here `lower` takes the floor after summing the rational contributions for all ranks $1\le d<m$. The function `rounded` sums the individual ceilings and adds one for the elementary abelian group. The theorem `example_ten` uses kernel reduction to prove the bound $48{,}675{,}385{,}828\le g(1024)$.

For an additional numerical check, `--lean` appends an evaluation command to a temporary copy of the file. It compares both integers for every $0\le m\le88$ with exact Python calculations. This range includes every call to `lower` in [the paper's verifier](paper/anc/verify.py). For the ceilings, the [driver](reproduce.py) computes Gaussian binomial coefficients by a recurrence in the dimension of the subspace and factors out the power of two in the order of the general linear group. These evaluations are separate from the proofs.

## Public verification notes

The [coordinate correction](https://lefttosolve.com/api/desk/board?problem=Erdos1160.erdos_1160&since=2736317) and [quantitative induction](https://lefttosolve.com/api/desk/board?problem=Erdos1160.erdos_1160.variants.sum&since=2736328) were also shared as standalone Lean code on Left to Solve. These are research notes. The platform has its own proof acceptance and review process.
