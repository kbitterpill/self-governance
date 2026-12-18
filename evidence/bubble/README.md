# The Bubble Condition for Self-Avoiding Walks

[Paper](../../papers/bubble.pdf) · [LaTeX](bubble.tex) · [Application to four-dimensional counts](../count/README.md)

The critical two-point function $G(x)$ sums the weights of walks ending at $x$, normalized by their exponential growth. The critical bubble is $\sum_x G(x)^2$. [Corollary 1](../../papers/bubble.pdf#page=2) proves that this sum diverges in dimensions one through four for symmetric finite-range walks with strict self-avoidance or a fixed pair penalty.

## Proof

Sections 2–3 and 5–6 give the contradiction. A finite bubble would bound the mean squared displacement by a constant times the length. For lengths from $N$ to $2N-1$, at least half the mass would fit in a ball of radius proportional to $\sqrt N$. By Cauchy–Schwarz, the contribution from that band is at least a constant times $N^{2-d/2}$. [At dimension four](../../papers/bubble.pdf#page=12), every disjoint band contributes at least the same positive constant. Summing over the bands contradicts finiteness.

[Theorems 1 and 2](../../papers/bubble.pdf#page=2) also derive a Brownian limit, convergence rates and an endpoint local limit theorem under the finite-bubble hypothesis. The argument for divergence is independent of the [count paper](../../papers/count.pdf).

## Calculations

Run `python3 -B tools/check.py` from the repository root. [check_glue.py](check_glue.py) checks the last-contact rule and both possible joins on short weighted walks. [check_bubble.py](check_bubble.py) checks the error bound for omitted returns in four dimensions and determinant cancellations for two-state chains. See the [join calculations](check_glue.txt) and [return counts](check_bubble.txt).

To rebuild the paper, run `tectonic --untrusted bubble.tex` in this directory.
