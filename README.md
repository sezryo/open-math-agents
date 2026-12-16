# When do groups of order $2^m$ form a majority?

**Yve (Yiwei) Meng** · 16 December 2026 · 31 pages · Preprint

[Read the paper](paper/Meng-Dyadic-Groups.pdf) · [LaTeX source](paper/main.tex) · [Source with ancillary files](paper/Meng-Dyadic-Groups-arXiv.tar.gz) · [Reproduce the checks](REPRODUCE.md) · [BibTeX](CITATION.bib)

There are 2,328 isomorphism classes of groups of order 128 and only 1,268 of all smaller positive orders combined. Extend the count through order 255, however, and the groups of order 128 lose their majority. At order 256 this changes for good.

Write $g(n)$ for the number of isomorphism classes of groups of order $n$. The last column below counts all orders from 1 through $2^{m+1}-1$ except $2^m$ itself.

| $m$ | Order $2^m$ | At that order | Below that order | All other orders in the extended count |
|---:|---:|---:|---:|---:|
| 6 | 64 | 267 | 319 | 1,001 |
| 7 | 128 | 2,328 | 1,268 | 4,684 |
| 8 | 256 | 56,092 | 7,012 | 36,712 |
| 9 | 512 | 10,494,213 | 92,804 | 1,265,679 |

## What the paper proves

* **Theorem A.** From $m=7$ on, $g(2^m)$ exceeds the sum over all smaller positive orders.
* **Theorem B.** From $m=8$ on, the groups of order $2^m$ keep a strict majority for every upper cutoff $X$ with $2^m\le X<2^{m+1}$. Both starting exponents are best possible. For $m\ge9$ the two sums over other orders are strictly below $2^{-m^2/20}g(2^m)$ and $2^{-m^2/50}g(2^m)$, respectively.
* **Theorem C.** The inequality $g(2^a p)<g(2^{a+1})$ holds for every odd prime $p$ exactly when $a\ge5$. The sharper bound involves the ratio $247/267$. Equality occurs at $a=5$ and $p=97$, since $g(3104)=247$ and $g(64)=267$.

The key counting argument marks several central extension classes at once. Independence modulo classes inflated from abelian extensions keeps the abelianization fixed. This controls the number of cyclic actions in the prime comparison. The finite estimates run through $m=1023$. Section 10 treats every larger exponent analytically.

## Scope and prior work

The paper addresses [Erdős problem 1160](https://www.erdosproblems.com/1160) and [Blackburn, Neumann and Venkataraman, Questions 22.16–22.18](https://doi.org/10.1017/CBO9780511542756.023). [Guillabert and Camelo](https://github.com/max-otc/crx-erdos-1160/blob/55adde401cba48c5834bb3d6121f05151de1561f/paper/erdos-1160.pdf) give the pointwise argument. The eventual sum inequality follows from [Su and Xia](https://arxiv.org/abs/2610.11092v1) and [Li and Qiao](https://arxiv.org/abs/2610.14509v3). An [independent Lean project](https://github.com/siddsrini/erdos-1160-sum-lean/tree/f333f523d493cc61393019abc6c068bf61324d08) proves the eventual sum statement. This manuscript focuses on the explicit thresholds and uniform bounds.

The proofs combine group theory and finite calculations. The included Lean files check selected arguments. Some results take the census and group-theoretic estimates as explicit hypotheses. The [verification guide](REPRODUCE.md) lists those dependencies. The paper discloses substantial use of OpenAI Codex in the arguments, computations and writing. It has not undergone peer review.

## Quick check

With Python 3.10 or newer, run the paper's finite verification from the root of this distribution.

```sh
python3 -IB paper/anc/verify.py
```

This uses the standard library and the supplied text files. The final line should read `All checks through m = 1023 passed.` The [full transcript](results/paper.txt) includes the closest scaled bound and the counts of cases examined.

## Citation

Yve (Yiwei) Meng, *When do groups of order $2^m$ form a majority?*, preprint, 16 December 2026. [BibTeX](CITATION.bib) · [Citation File Format](CITATION.cff)
