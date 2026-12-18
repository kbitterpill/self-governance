# Sign Alternation for Self-Avoiding Walk in High Dimensions

[Paper](../../papers/walks.pdf) · [LaTeX source](walks.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#walks)

[Clisby and Slade, §6.1](https://personal.math.ubc.ca/~slade/clisby_slade.pdf#page=19) asked whether the signs observed by enumeration persist. [Theorem 1](../../papers/walks.pdf#page=2) proves strict alternation for every length from two onward in every sufficiently high dimension. A single dimension bound works simultaneously for all lengths.

### Reproduce the finite counts

~~~sh
sh verify.sh
~~~

Run from this folder with Python 3.11 or later. The script compares three outputs with the supplied records. [check_ears.py](check_ears.py) tests both ways to choose cycles through a marked edge. [check_signs.py](check_signs.py) computes coefficients through length 12 by two methods. [check_bridge.py](check_bridge.py) independently enumerates paths with finite memory. Sections 2–5 prove the uniform estimates and the sign theorem.

To regenerate the orbit table from scratch, use a C++17 compiler.

~~~sh
c++ -O3 -std=c++17 walk.cpp -o walk
./walk > regenerated.txt
cmp walk.txt regenerated.txt
~~~

Build the manuscript with `tectonic --untrusted walks.tex` from this folder.
