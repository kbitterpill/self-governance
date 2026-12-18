# Markov and Graver Complexity of Complete Bipartite Graphs

[Paper](../../papers/layers.pdf) · [LaTeX source](layers.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#layers)

[Theorems 1 and 2](../../papers/layers.pdf#page=1) give matching leading logarithms for Markov and Graver complexity when both dimensions grow and establish existence of the exponential growth rate when one is fixed. For three rows the bound rules out the formula recorded by [Kosta and Thoma](https://arxiv.org/pdf/1809.09932#page=1) for every m ≥ 4096. This is a sufficient cutoff. See [earlier results](sources.md).

The [ten-layer example](../../papers/layers.pdf#page=3) has 1,024 ways to pair the entries. Only two preserve all pairwise margins, and they differ in every layer. The asymptotic construction produces two-table fibers requiring changes in exponentially many layers.

### Replay the checks

~~~sh
for f in code/check_*.py
do
    python3 -B "$f" || exit 1
done
~~~

- [Switches](code/check_switches.py) enumerates all 1,024 choices, tests the doubling construction and verifies the routed circuit with 1,223 layers.
- [Diagonal transfer](code/check_diagonal.py) and [block elimination](code/check_block.py) recover the dependence coefficients by exact linear algebra.
- [Three columns](code/check_markov3.py) and [contraction](code/check_contract.py) verify the matching examples and transfer identities.
- [Geometry](code/check_geometry.py) and [scalar estimates](code/check_scalar.py) check the finite comparisons used in the determinant bound. The limit arguments and analytic inequalities appear in the manuscript.

The two diagrams are included. To regenerate them, run `python3 code/figures.py` with ReportLab.

Build from this directory with `tectonic --untrusted layers.tex`.
