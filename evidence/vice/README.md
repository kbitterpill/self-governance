# The Last Vice

[Paper](../../papers/vice.pdf) · [Source](vice.tex) · [Exact arithmetic](certificate.py)

The doer can surrender a habit on Sunday. The planner decides whether to deliver a promised reward on Monday. If surrender leaves nothing the doer can do to affect the planner, a costly reward is no longer credible. A costly way back can restore the bargain.

## Reproduce the example

Run from this directory with Python 3.11 or later. All scripts use the standard library.

~~~sh
python3 -IBS certificate.py
python3 -B example.py
python3 -B reopen.py
python3 -B brute.py
~~~

The exact check enumerates consecutive integer deletion schedules that finish with one guaranteed unit. It checks promised payments, discounted costs and the 3.3 reopening ceiling. The paper gives the general incentive argument.

The remaining scripts compare the formulas with numerical payoff sets. Run them from the same directory so that they can import the local helpers.

| Program | Comparison |
|---|---|
| [reopen.py](reopen.py) | Reinstatement effort inside and outside the interval, and uncertain endings |
| [brute.py](brute.py) | Whole units and guaranteed rewards |
| [divisible.py](divisible.py) | Gradual reduction versus immediate restraint |
| [favors.py](favors.py) | Finite sequences of concessions |
| [help_and_next.py](help_and_next.py) | Which reward is guaranteed and which habit remains |
| [caps.py](caps.py) | Random arrivals of new opportunities |

At exactly 1.5 points of effort per game, reinstallation after nonpayment can be a best response by indifference. The paper's statements are about existence. The best outcome need not be the only equilibrium.
