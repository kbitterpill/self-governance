# Formal verification of the forecast tests

The formal model starts in [Market.lean](Market.lean). Utility is real-valued, strictly increasing and strictly concave on the nonnegative half-line and normalized to zero at zero. There is no differentiability premise. Values at negative quantities are immaterial. Every optimizer comparison in the model is over the entire affordable interval. The Bellman equations hold at every nonnegative wealth. The stationary value need not be continuous, concave or unique.

The ongoing transfer price is q, so R = 1/q. The first price p may differ. A choice is specified by the next balance after interest. A model includes the acting continuation coefficient d, the forecast coefficient e, the coefficient l of temptation and the perceived intensity g. The long discount is e + g(e − l). The manuscript shows how this parametrization recovers the original short factors. The propositions concern choice in that model and do not rely on an optimization log or a presupposed first-order condition.

## Main statements

| File | Statement or role |
|---|---|
| [Household.lean](Household.lean) | `Future.Model.household` gives the 2% then 4% result directly from the two optimizers, bounded stationary continuation and price. It joins the forecast, strict partial naivete, the spending bound after closure, compensation and the strict menu comparison. `rounded` checks a forecast error above 15 with independent errors of up to half a unit in the two purchases and last balance. |
| [Saving.lean](Saving.lean) | `saving_forecast` takes only the first purchase and transfer at the constant price, plus the forecast to test. `saving_any_intro` allows every first price from q to one, excluding one. `observed` makes the corresponding comparison to a second actual choice. `same_gross_return` gives the 4% illustration. |
| [Policy.lean](Policy.lean) | `Delay` is precisely the boundedness of the discounted payoffs to delaying all unit spending. It does not assume a growth bound for the continuation. |
| [Long.lean](Long.lean) | The larger-transfer inequalities, including `strong_initial_example`. The forecast above 52/3 requires no observation of the second choice and no tail bound in this example. |
| [Bound.lean](Bound.lean), [Foresight.lean](Foresight.lean) | Bounds from the two prices and the exclusion of concave continuation. A bounded exponential solution is proved concave. |
| [Right.lean](Right.lean), [Offer.lean](Offer.lean), [FeeCompare.lean](FeeCompare.lean) | Replanning, fixed-transfer compensation, optimized gains and the weak fee ordering under full replanning. Strict inequality of the two fee thresholds under smoothness is a written result. |
| [FloorTheorem.lean](FloorTheorem.lean), [FloorRoot.lean](FloorRoot.lean) | The weaker stationary test without any tail assumption. The latter module proves existence and uniqueness of the implicit root, and the strict bound on every forecast. |

The other modules develop the comparisons. The Intense modules derive the restrictions a small forecast puts on parameters. Powers derives a suitable exponent and PowersGrowth proves the required tail control. The Contact modules choose a price whose supremum can be approached on both sides of the reported balance. PriceDual and PriceContact use that same price in both value comparisons. The combined theorem `Future.Model.preserve` has no contact-price, smooth-policy or unobserved-optimality-premium premise.

## What this does not certify

No existence assumption is inferred from a test passing. The positive utility constructions, exact smooth fitting, strict price and sensitivity results, the power-growth rate, the extension to minus infinity at zero and empirical suitability are outside this formalization. An implication for unbounded exponential planning uses the ordinary stream-value interpretation in the paper. Where the formal statement requires a bounded continuation it says so explicitly.

## Rebuild

Use Lean 4.33.0 with its matching leanchecker and a prebuilt Mathlib checkout at commit db584cd6d46c92f209a44c0f1c829460d327499d. Put that Lean toolchain's bin directory on PATH. Set MATHLIB_ROOT to the absolute Mathlib checkout containing .lake, or provide absolute Mathlib and dependency paths in LEAN_PATH. From this folder run

~~~sh
bash replay.sh
~~~

The script works in a fresh temporary directory, compiles with warnings as errors, checks the individual modules and replays the combined top-level file and its dependencies in a fresh kernel process. [Recorded output](verification.txt) includes the axiom reports. The only axioms used are propext, Classical.choice and Quot.sound. Review of the economic interpretation is independent of kernel acceptance.
