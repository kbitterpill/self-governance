# Counting Vertices of Polystochastic Polytopes

[Paper](../../papers/vertices.pdf) · [LaTeX source](vertices.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#vertices)

For fixed dimension d ≥ 3, the number of vertices grows as n raised to (d + o(1))n^(d−1). If all entries must have least common denominator exactly q, the leading coefficient is min(q,d). [Theorem 1](../../papers/vertices.pdf#page=1) gives the asymptotics along all integer orders. It answers [Potapov and Taranenko’s Conjecture 1](https://arxiv.org/pdf/2406.14160#page=4) and attains the [three-dimensional upper bound](https://arxiv.org/pdf/2604.09290#page=17).

In three dimensions the restriction to halves gives coefficient two. Allowing thirds already achieves the unrestricted coefficient three. The argument starts with Latin arrays, removes dependent columns and uses local constraints to fix the missing values.

### Exact calculations

~~~sh
python3 -B code/check_cube.py
python3 -B code/check_anchor.py
python3 -B code/check_layout.py
~~~

These scripts test the replacement and the final rank of its support, the prescribed fractions, and the block layout. [Figure 1](../../papers/vertices.pdf#page=8) illustrates the replacement. The counting and concentration estimates are proved in the manuscript. The figure is included and can be redrawn with ReportLab using `code/figures.py`.

Build from this directory with `tectonic --untrusted vertices.tex`.
