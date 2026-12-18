# The Cheapest Prize for a Sophisticated Present-Biased Agent

[Paper](../../papers/prize.pdf) · [LaTeX source](prize.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#prize)

In the five-edge project a prize from 120.60 up to, but excluding, 132 induces completion. At 132 a future self can take a detour costing 111 instead of 93. Anticipating that choice, the worker declines to start until the prize reaches 138.60.

[Theorem 1](../../papers/prize.pdf#page=1) resolves the first question in [Kleinberg, Oren and Raghavan, §3.3](https://arxiv.org/pdf/1603.08177#page=15). The construction encodes an assignment in a single terminal reward. The project is fixed throughout. The reduction and the sharp approximation lower bound are written proofs.

### Reproduce the calculations

Run these commands from this folder with Python 3.11 or later.

~~~sh
python3 -B code/task_graph_check.py
python3 -B code/independent.py
python3 -B code/population.py
python3 -B code/targets.py
~~~

The first two implementations compute completion intervals independently. One merges the intervals as it works backward. The other evaluates the graph at every event at which behavior may change. The last two programs verify the population and price comparisons. Each program’s recorded output is in [code](code/). The main repository check compares all four outputs byte for byte.

The five vector figures are included. Running `python3 code/figures.py` with ReportLab installed redraws them.

Build the manuscript with `tectonic --untrusted prize.tex` from this folder.
