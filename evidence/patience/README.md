# If Patience Has an End Date

[Paper](../../papers/patience.pdf) · [LaTeX source](patience.tex) · [Duration figure](duration-figure.pdf)

The saver starts with 145 and wants more than 159.50. The extra weight on future utility rises from 0.13 to 0.141, then returns to 0.13 when the intervention expires. Nothing else about income, credit or returns changes. A plan may condition on past transfers and public draws. Its response to a withdrawal has to be optimal for the later chooser carrying it out.

## What changes with duration?

| Announced duration of greater patience | Earliest decision above the goal |
|---|---:|
| None | 38 |
| One decision | 13 |
| Two | 7 |
| Three | 4 |
| Four to ten | At expiry |
| Eleven to thirteen | One after expiry |
| Fourteen to eighteen | Two after expiry |
| Nineteen to thirty-six | Three after expiry |
| Thirty-seven or more, finite | Four after expiry |
| Permanent | Unreachable |

A more patient successor can take better care of the money left after an early withdrawal. That makes the withdrawal more attractive today. An announced last decision leaves room for the original, less patient response tomorrow. The dates above are the fastest achievable paths in a constructed game.

The companion [stationary saving paper](../../papers/saving.pdf) requires the same continuation at the same balance. Here the history leading to the balance can matter. The timing of expiry and whether the decision maker gets advance notice are distinct questions.

## Reproduction

From this directory run the following commands with Python 3.11 or later. The standard library suffices. These programs use integer interval bounds and print rounded results.

~~~sh
python3 -IBS saving_certificate.py
python3 -IBS tomorrow_check.py
python3 -IBS duration_check.py
python3 -IBS calendar_check.py
python3 -IBS hazard_check.py
~~~

| Check | Scope |
|---|---|
| [Baseline](saving_certificate.py) | Roots, slopes, response table and bounds at large balances |
| [Successor](tomorrow_check.py) | The one-successor comparison and inverse calculations used by the calendar test |
| [Duration](duration_check.py) | Transfer bounds and the finite-duration recurrence |
| [Calendar](calendar_check.py) | The withdrawal example, the 38-decision bound, final steps and the effect of erasing history |
| [Random expiry](hazard_check.py) | Probability intervals through 0.01 under both announcement timings |

The equilibrium and existence arguments are written proofs. The top-level check compares the outputs with the saved calculations. Run `tectonic --untrusted patience.tex` for the paper. The included figure can be rebuilt with `python3 -B duration_figure.py` and ReportLab.
