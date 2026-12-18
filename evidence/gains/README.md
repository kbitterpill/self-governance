# The Price of Equal Gains

[Paper](../../papers/gains.pdf) · [LaTeX source](gains.tex) · [Allocation rule in Lean](lean/Honest.lean)

Two people divide goods without money. Each assigns a total value of one across all goods. Splitting each item in half gives everyone one half. Can a rule that rewards telling the truth guarantee a larger fraction of the best possible combined value?

[Han, Su, Tang and Zhang, Question 2](https://www-cs.stanford.edu/people/hongyang/strategy_proof_allocation.pdf#page=3) ask for a guarantee above 50% across all item counts. [Freeman and coauthors, Definition 14 and Corollary 2](https://www.rupertfreeman.com/wagering-fair-division-journal-full.pdf#page=15) obtain a ceiling under a smoothness assumption. Our allocation rule can jump at a tie.

## The calculation

Consider two people who value Monday and Friday at (2/3, 1/3) and (1/3, 2/3). Their total variation distance d is one third. The first person receives two thirds of Monday and one third of Friday, the other gets the remaining shares. Both get value 5/9, giving 10/9 combined. The best informed assignment is worth 4/3. The ratio is 5/6.

More generally, the rule gives combined value 1 + d² against the efficient benchmark 1 + d. The minimum occurs at d = √2 − 1, so the guarantee is 2(√2 − 1), about 82.84%. Establishing that no other truthful mechanism can improve this guarantee uniformly over item counts takes the upper-bound argument in Section 2. A rule tailored to a fixed number of goods can do better.

## Reproduction

From this directory, run these commands using Python 3.11 or later.

~~~sh
python3 -IBS check_disposal.py
python3 -IBS check_mixtures.py
python3 -IBS check_rights_ratio.py
python3 -IBS check_agendas.py
python3 -IBS check_individual.py
python3 -IBS check_angles.py
python3 -IBS check_subdivision_frontier.py
~~~

The checks cover finite certificates, mixtures, unequal starting rights, comparisons across lists, the individual benchmark and the subdivision examples. The finite disposal calculation gives a separate explicit ceiling below 5/6. The sharp uniform upper bound uses a limiting argument.

To rebuild the paper, run `tectonic --untrusted gains.tex`. The eight vector figures are included. To regenerate them, run `figures.py`, `newcharts.py`, `individual.py`, `anglefigs.py` and `paired.py` in a working copy with ReportLab installed.

## Formal proof scope

The [Lean project](lean/) pins Lean 4.33.0 and Mathlib. From the lean directory, run `lake update`, `lake exe cache get` and `lake build`. To replay an individual module run `lake env leanchecker --fresh -v Honest`, substituting the corresponding module name below. Dependency setup requires a compatible cache or network access.

| Module | What it checks |
|---|---|
| [Honest](lean/Honest.lean) | Feasibility, truthfulness for both agents, equal gains and the welfare identity for the construction |
| [ConsentBound](lean/ConsentBound.lean) | Finite-grid estimate for the worse-off party |
| [LabelComparison](lean/LabelComparison.lean) | Payoff jumps and aggregation over relabelings |
| [TwoMoves](lean/TwoMoves.lean) | Local transfer bounds and passage from mesh inequalities to a limit |
| [Odds](lean/Odds.lean) | Incentives for the ratio allocation and unequal-rights comparisons |
| [Subdivision](lean/Subdivision.lean) | Support moments, derivative calculations and finite lottery bounds |
| [FreeDisposal](lean/FreeDisposal.lean) | Cutoffs with unused shares and accumulated comparison errors |

The construction of a common opponent, the reduction to test inequalities, and the general representation and optimization arguments are written proofs.
