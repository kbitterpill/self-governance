# A Curved Boundary That Becomes a Line

[Paper](../../papers/curvature.pdf) · [LaTeX source](curvature.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#curvature)

[Hörner, Takahashi and Vieille](https://cowles.yale.edu/sites/default/files/2022-08/d1848.pdf#page=17) asked whether their example has a nonpolygonal perfect public equilibrium payoff set for each sufficiently high fixed discount factor. Polygons can converge to a curved set, so the shape of the limit alone does not settle the question.

[Theorem 1](../../papers/curvature.pdf#page=2) gives an open interval on which the boundary is strictly concave for every sufficiently high discount factor. The same interval lies on a straight segment in the limit. The distance to the limiting line is exponentially small in the effective horizon. The arc is on the upper-left boundary, where increasing the first coordinate also increases the second.

### Exact calculations

~~~sh
python3 -IBS check.py
~~~

The script verifies the local incentive comparisons, supporting directions, affine maps and drift signs with rational arithmetic. [check.txt](check.txt) contains the reference output. The continuation and strict concavity arguments are written proofs.

Build from this directory with `tectonic --untrusted curvature.tex`.
