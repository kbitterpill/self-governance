# Three Colors Suffice for Universality of Transportation Polytopes

[Paper](../../papers/colors.pdf) · [LaTeX source](colors.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#colors)

[Yu’s two questions](https://optimization-online.org/wp-content/uploads/2026/10/local_threshold_preprint.pdf#page=22) ask whether a rational polytope can be represented as the complete feasible set of a three-way table with binary line sums and at most three available entries per line, and whether one axis can have length three. The construction in [Theorem 1](../../papers/colors.pdf) does both.

The reduction encodes a triple of literals summing to one by fractional edge colors. For a triple system each variable can be read off a single entry, and the construction preserves denominators. General rational inputs first undergo affine rescaling.

### Reproduce the construction

~~~sh
python3 -IBS slim.py
python3 -IBS replay_signed.py
~~~

[slim.py](slim.py) constructs the graph, enumerates its available triangles, verifies the line sums and computes rational ranks. The [reference examples](slim-check.txt) include three unique tables with least common denominators 7, 55 and 317. [replay_signed.py](replay_signed.py) uses the same generator and reconstructs the available cells from the margins for 64 single equations and 4,096 pairs of equations. It tests the affine identities and the rank after adjoining variable readouts. Nullity here refers to the linear equations before imposing nonnegativity.

Build from this directory with `tectonic --untrusted colors.tex`.
