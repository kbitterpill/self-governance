# Why the Fourth Place Is Different

[Paper](../../papers/fourth.pdf) · [LaTeX source](fourth.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#fourth)

The order of inspection is fixed before the offers are realized. The buyer can adapt every acceptance decision. The benchmark is the worst ratio to hindsight over all common laws and horizons.

- [Part I](../../papers/fourth.pdf#page=1) proves a uniform neighborhood of the i.i.d. case for capacities two and three, and analyzes how often one decision about the order is needed.
- [Part II](../../papers/fourth.pdf#page=31) constructs a counterexample for each capacity of four or more. A single distribution can improve in stochastic order and be arbitrarily close to the others in total variation, yet every preassigned order falls below the i.i.d. benchmark.

### Reproduce the finite comparisons

~~~sh
python3 -B code/check_timing.py
python3 -B code/check_mixture.py
python3 -B code/check_grouped.py
python3 -B code/check_offers.py
python3 -B code/check_powers.py
~~~

The first three scripts check timing, the permission lottery and the correlated scheduling argument. The last two reproduce the six-offer example and verify exponent comparisons in the construction. With four places and six offers, one decision about timing raises the expected payoff from 225/16 to 226/16. This example illustrates the timing mechanism. The strict crossing of the benchmark is proved by the asymptotic construction in Part II.

The [i.i.d. horizon theorem](../selection/src/Adaptive.lean) is the discrete input to the comparison. The [selection package](../selection/README.md) contains its formal proof. The new heterogeneous-order arguments are in the manuscript.

Build from this directory with `tectonic --untrusted fourth.tex`.
