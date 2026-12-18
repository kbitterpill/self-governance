# Counting Self-Avoiding Walks in Four Dimensions

[Paper](../../papers/count.pdf) · [LaTeX](count.tex) · [The bubble condition](../bubble/README.md)

Let $c_n$ count the nearest-neighbor walks of length $n$ from the origin that never visit a site twice, and let $\mu$ be their exponential growth constant. [Theorem 1](../../papers/count.pdf#page=1) gives $c_n/\mu^n\to\infty$ in dimension four. The same conclusion holds for the weighted count when each repeated pair of visits has weight $0 < q < 1$.

## Proof

1. Sections 1–4 use Kesten’s two-step ratio theorem to turn a bounded subsequence into long intervals of bounded normalized counts. These intervals yield stationary walk laws.
2. Sections 5–12 compare intersections of stationary paths. Doubling the frequency multiplies volume by sixteen in dimension four. Quadrupling the time gives the same factor in the squared norm.
3. Sections 13–17 transfer the estimate to finite walks. A bounded subsequence would force the [critical bubble to be finite](../../papers/count.pdf#page=24). [Corollary 1 of the second paper](../../papers/bubble.pdf#page=2) rules this out independently.
4. [Appendices A–F](../../papers/count.pdf#page=25) treat repulsion of fixed strength. [Appendix G](../../papers/count.pdf#page=33) gives the corresponding equivalences in higher dimensions.

The [predicted rate](https://arxiv.org/pdf/1206.2092#page=5) is a constant times the fourth root of log n. Theorem 1 establishes divergence.

## Calculations

Run `python3 -B tools/check.py` from the repository root to compare these calculations with the stored outputs.

| Program | Calculation |
|---|---|
| [lattice.py](lattice.py) | Counts strict walks through nine steps using signed coordinate symmetries and checks the first five lengths by direct enumeration. |
| [check_strict.py](check_strict.py) | Tests the contact switch for pairs of walks and checks the manuscript references. |
| [verify_volume.py](verify_volume.py) | Tests the angular inequality and the critical volume factor. |
| [verify_transfer.py](verify_transfer.py) | Checks the ordering of encounters used to transfer the stationary estimates. |
| [switch_independent.py](switch_independent.py) | Enumerates the first-visit switch independently. |
| [check_soft.py](check_soft.py) | Checks repeated visits, the weighted switch and the order of ties. |

To rebuild the paper, run `tectonic --untrusted count.tex` in this directory.
