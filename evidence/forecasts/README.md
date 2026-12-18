# What Did the Household Expect to Save?

[Paper](../../papers/forecasts.pdf) · [LaTeX source](forecasts.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#forecasts)

The household buys 104 and leaves enough to have 154 at its next decision. It then spends 153, leaving one unit that grows to 1.04. Both rates were known in advance. At 2% followed by 4%, every feasible forecast of the last balance exceeds 52/3. At a constant 4%, the corresponding bound is 1300/233 under the paper’s condition on the value of deferred spending.

### Reproduce the examples

~~~sh
python3 -B code/check_examples.py
python3 -B code/forecast.py
~~~

The first command checks the arithmetic, compensation comparisons and the weaker test without a bound on deferred consumption. The second prints the household records and forecast floors. The [formal guide](formal/README.md) maps the model assumptions and theorems to Lean declarations. [Household.lean](formal/Household.lean) connects the numerical record to choices at the two dates. The paper gives the economic interpretation, smooth constructions and opposite-rate examples.

The figure is included. To regenerate it, run `python3 code/figure.py` with ReportLab.

Build the manuscript with `tectonic --untrusted forecasts.tex` from this folder.
