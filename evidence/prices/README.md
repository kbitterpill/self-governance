# How Much Is Another Price Worth?

[Paper](../../papers/prices.pdf) · [LaTeX source](prices.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#prices)

[Jin and Li, §7](https://arxiv.org/pdf/2611.29933#page=23) asked for the exact worst-case revenue share for three or more prices. The price list limits the number of distinct offers, but buyers may receive different offers. At fixed stock, first let the effect of losing any one buyer vanish, then let stock grow.

With three prices the exact guaranteed share is (e² − e)/(1 + e² − e), about 82.3657%. One price guarantees 50%, two guarantee about 73.1059%, and four about 86.9563%.

### Reproduce the price table

~~~sh
python3 -B code/price_table.py
python3 -B code/verify_competition.py
~~~

The first command evaluates the renewal formula at one through ten prices and checks the printed table. The second checks the finite probability comparisons with rational arithmetic.

For the independent linear program and high-precision inventory calculations, install NumPy, SciPy and mpmath.

~~~sh
python3 -B code/profile.py
python3 -B code/verify_inventory_coefficient.py
~~~

[Lean](formal/README.md) proves the optimum over decreasing profiles and the renewal formula, including the two- and three-price constants. The [paper](../../papers/prices.pdf#page=7) gives the transfer to markets and the finite-inventory proofs.

Build the manuscript with `tectonic --untrusted prices.tex` from this folder.
