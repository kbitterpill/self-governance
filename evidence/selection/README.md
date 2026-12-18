# Every finite selection horizon beats the limit

**Start with [Adaptive.lean](src/Adaptive.lean), theorem `Selection.Horizons.adaptive_horizons`.** This is a Lean proof of the adaptive i.i.d. horizon comparison. It is independent of the Python arithmetic and the local research workspace. The accompanying manuscript is *The worst horizon for adaptive selection*. The argument applies to every positive integer capacity and every finite horizon.

## The question

Take n independent offers from a known common probability law. After seeing an offer the buyer can irrevocably accept or reject it. Up to k acceptances are allowed. Divide the best expected online sum by the expected sum of the best k sample values, or all values when n < k. Let g(k,n) be the infimum over all Borel laws on the reals with nonnegative rewards almost surely and finite positive mean.

The linked theorem requires only k > 0. It proves all of the following together.

1. As n tends to infinity, g(k,n) converges to its infimum over all n > 0.
2. The infimum over n ≥ k has that same value.
3. Every finite positive horizon has a strictly larger guarantee.
4. For n ≥ k, the gap is at least 0.004 sqrt(k)/n.

The distribution in the infimum may change with the horizon. The theorem does not assert that every pair of consecutive horizons is ordered, or that guarantees for one fixed distribution decrease. There is no assumed asymptotic solution, Poisson optimal policy, externally computed numerical table or restriction to a schedule of cutoffs. The paper separately identifies the limit with the infimum in a finite-rate stochastic Poisson model. The proof here establishes the horizon question directly over finite experiments. It uses explicit Poisson count formulas in analysis, without formalizing the whole continuous-time stochastic model.

The motivating question is in [Jiang, Ma and Zhang, Section 1.2](https://arxiv.org/pdf/2205.00588#page=6). The [October 2026 Evidence Press candidate](https://evidencepress.org/releases/iid-multiunit-prophet-limits/) addresses fixed-capacity limits. [Fang’s two-choice preprint, p. 2](https://hexagonmath.org/pdf/2612.00548v1#page=2), distinguishes the remaining larger capacities. The mathematical and formal work here was developed by OpenAI Codex with parallel internal agents. Independent assessment of the statement, correspondence to the literature and priority remains valuable.

## Exactly what is measured

- [Adaptive.lean](src/Adaptive.lean) defines the online value as the supremum of actual policy rewards, and the denominator by integrating a pointwise best subset against the product probability law. It takes the infimum of their ratio over the stated Borel laws. The lemmas objectives, legal_denominator, nonempty and bounded rule out spurious optima, zero denominators for admissible inputs, empty families and unbounded infima. The theorem attained gives an actual deterministic measurable optimizer. The inequality before taking the infimum also holds for integrable signed offers when accepting is optional.
- [GeneralPolicy.lean](src/GeneralPolicy.lean) defines the entire policy tree. The decision can be a measurable probability depending on the full observed history, the current offer and the realized sequence of earlier decisions. The two actions have independent continuation subtrees. No future offer is an argument. Expected rewards average over the behavioral randomization. [GeneralEvaluation.lean](src/GeneralEvaluation.lean) integrates the tree on the independent sample. [GeneralOptimal.lean](src/GeneralOptimal.lean) proves dominance and attainment of the Bellman value. [GeneralMax.lean](src/GeneralMax.lean) and [GeneralProphet.lean](src/GeneralProphet.lean) construct the sample benchmark and prove its integrability.
- [Integrable.lean](src/Integrable.lean) and [AllHorizons.lean](src/AllHorizons.lean) prove equality between the worst Bellman ratios on finite laws and on the full class, including n < k. The embedding in [GeneralEmbed.lean](src/GeneralEmbed.lean) permits repeated labels and arbitrary real weights. [GeneralTransfer.lean](src/GeneralTransfer.lean) uses finite approximations and the n times mean absolute error stability bounds for both objectives.

## The mathematical chain

- [Guarantee.lean](src/Guarantee.lean) defines gamma as the infimum on finite laws, proves it is valid even on a zero benchmark, and defines beta by a limsup. [StoppedDirectCheck.lean](src/StoppedDirectCheck.lean) proves the presence of difficult finite laws for every sufficiently large horizon, with positive slack at each fixed capacity. It gives the strict cost bound on that limsup. This use of the limsup avoids presupposing convergence.
- [EveryCapacity.lean](src/EveryCapacity.lean) joins the ranges. [Horizon.lean](src/Horizon.lean) shows how the lower estimate at every finite horizon implies convergence and the infimum identity. [Spare.lean](src/Spare.lean) covers more slots than offers. These files do not import a result about Poisson optimal stopping.
- [ClockTransfer.lean](src/ClockTransfer.lean) builds a transformed finite law, uses its optimal policy, interpolates inventory flows and extracts a subsequence at the limsup. The argument compares finite horizons N and n whenever N ≥ 2n − k. [Staggered.lean](src/Staggered.lean) and its dependencies prove the half-step integral inequality, including the first cell and terminal inventory. [FiniteGuarantee.lean](src/FiniteGuarantee.lean) passes to the actual weighted finite-law objective. Some intermediate theorems are conditional on paths or scalar inequalities. The top-level result supplies all those inputs.
- [CountBridge.lean](src/CountBridge.lean) supplies the needed full scalar inequality for 50k ≤ 39n. [CountMaximum.lean](src/CountMaximum.lean) locates the unique maximum strictly between k and k+2/3. [CountRobbins.lean](src/CountRobbins.lean) proves the strict factorial corrections from the limit in Mathlib. [CountSharp.lean](src/CountSharp.lean) and [CountMargin.lean](src/CountMargin.lean) give the comparison for every intensity and the margin. A separate asymptotic estimate in [CountAsymptotic.lean](src/CountAsymptotic.lean) concerns the closed bound only.
- [StoppedDirect.lean](src/StoppedDirect.lean) converts a stopped reference process into a finite law with equally likely labels. [StoppedDual.lean](src/StoppedDual.lean), [StoppedEnvelope.lean](src/StoppedEnvelope.lean) and [StoppedWitness.lean](src/StoppedWitness.lean) prove the actual reward and prophet bounds. [StoppedCost.lean](src/StoppedCost.lean) and the reference-limit modules prove the strict analytic estimate for every capacity. The optional allocation formulation imported by [StoppedCheck.lean](src/StoppedCheck.lean) is not a premise of the direct result.
- [HighCheck.lean](src/HighCheck.lean) proves the high-share finite-law comparison including zero, one and two possible rejections. [UrnCorrection.lean](src/UrnCorrection.lean) and [UrnTime.lean](src/UrnTime.lean) account for unused time even after exactly k marked draws. [UrnAnalytic.lean](src/UrnAnalytic.lean) derives the margin for n ≥ k + 3. See HighCheck for the combined bound. The formal calculation uses discrete moment identities and rational polynomial inequalities. It bypasses the earlier table estimates retained in some auxiliary lemmas.

## Reproduce

This is a source-only package. It needs Python 3.10 or later, Lean 4.33.0, its leanchecker, and a precompiled Mathlib checkout at commit db584cd6d46c92f209a44c0f1c829460d327499d including the usual dependencies. The verification performed here used the Lean binary identifying itself as release commit d8b18978322de05a8f3dba51ef03cf5461676c17. Mathlib and Lean are not redistributed. Place the matching toolchain binaries on PATH. If using elan, make the matching toolchain the one used in temporary directories too.

From the extracted package root, set MATHLIB_ROOT to the absolute path of the Mathlib checkout and run

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B verify.py --jobs 2
~~~

Alternatively supply LEAN_PATH containing the absolute library paths to the compiled Mathlib and dependency objects. Use a clean library path with no copies of these local modules. The script follows the imports from Adaptive, checks that the supplied sources are exactly the required local dependency set, and builds them in an empty temporary directory with warnings treated as errors. It prints axiom reports and invokes Lean's own kernel replay in a fresh environment. Use one job on memory-constrained machines. To verify a single subproof one can add e.g. `--target CountBridge`.

The archived log records a clean build and fresh replay. The expected axioms are propext, Classical.choice and Quot.sound. The kernel replay is an internal Lean check, not a second independently implemented proof checker. A reviewer can audit the definitions even before running a build. The mathematical correspondence of those definitions to the economic question remains a human review task.

