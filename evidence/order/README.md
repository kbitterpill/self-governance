# Changing the Cutoff in Random-Order Selection

[Paper](../../papers/order.pdf) · [LaTeX source](order.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#order)

With independent offers arriving in random order, a single scheduled drop in the cutoff beats the [best fixed cutoff](https://arxiv.org/pdf/2108.12893#page=5) for every capacity of two or more. At two places the guarantee is at least 75%. The [ORdős entry](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/build/problems_source.json#L7928-L8029) attributes the question to Will Ma.

### Reproduce the examples

~~~sh
python3 -B code/check_policies.py
python3 -B code/check_three_quarters.py
python3 -B code/check_switch.py
python3 -B code/switch.py forty
python3 -B code/switch.py unequal
~~~

The forty-offer market has three possible values. The best fixed cutoff earns 74.22% of hindsight. An optimized schedule earns 84.17% and a rule that reacts to each offer earns 89.06%. The independent five-offer calculation enumerates every order, switch position and value realization. The three-quarter checker certifies the finite inequalities in the two-slot proof.

For the large-capacity calculation, run `python3 -B code/brownian.py` with a C++20 compiler on the path. It uses integer bounds for the backward and forward passes and checks that the control constant lies strictly between 0.15632 and 0.15696. The policy and asymptotic arguments are in the paper.

Build the manuscript with `tectonic --untrusted order.tex` from this folder.
