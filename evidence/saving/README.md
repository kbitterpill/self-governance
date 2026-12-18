# When can present-biased selves save?

Research preprint. All examples are theoretical. No personal data or estimated preference parameters are used.

## Reproduce the results

From the extracted directory run these commands with assertions enabled. The arithmetic checks take only Python's standard library. Tectonic uses the two supplied vector figures. Tested with Python 3.12.12 and Tectonic 0.17.0.

~~~sh
python3 -B replay.py
tectonic --untrusted stationary-saving.tex
~~~

The first command verifies SHA256SUMS and repeats the four calculations, comparing output with code/expected. The hashes check the supplied source files before rebuilding. The paper may have a different PDF timestamp after compilation. To redraw the optional figures in a working copy use Python with ReportLab 4.4.10 and its bundled Vera fonts.

~~~sh
python3 -B code/figures.py
~~~

- code/downward_example.py encloses a root of the stated indifference equation at the calibration on p. 820 of Cao and Werning. It verifies the marginal inequality and a profitable deviation by rational comparisons. That calculation supplies an illustration. The deviation on the whole open step follows by strict concavity alone.
- code/scalar_check.py certifies the numerical onset at fixed return and at fixed weight on future utility. The Bernstein subdivision in Section 8 excludes all missed roots, including an arbitrarily narrow candidate inside the tested intervals. The two sample economies also check how a deposit followed by a delay differs from holding. The brackets, changes of sign and strict inequalities use rational arithmetic.
- code/low_return_check.py repeats a subset of these calculations by a different route using the shape theorem in Section 7 and exact enclosures of fourth roots.
- code/two_step.py checks the logarithmic example and bounds a root of the implicit equation for the stronger two-decision guarantee at the published calibration. The rounded decimal display is for reading only. Signs use rational arithmetic.

## Replay the Lean proofs

Use Lean 4.33.0 and a built checkout of Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d with its dependencies. Set MATHLIB_ROOT to that checkout. Use absolute paths for the Mathlib libraries because the script compiles in a temporary directory. With the matching Lean toolchain active, run

~~~sh
export LEAN_PATH="$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)"
sh formal/replay.sh
~~~

If your Lake configuration prints relative search paths, resolve them against the checkout before running the script. The script prints the temporary build path, compiles from source, replays all modules and uses leanchecker --fresh on DelayPaths with all its imports. This can take several minutes. It requires the compiled Mathlib libraries. The verifier uses Lean's own kernel. The bundled formal/verification.txt omits the build directory. Only the standard axioms propext, Classical.choice and Quot.sound occur in the reports.

The formal game in GlobalStrictSaving.Market uses a for the floor, d for one minus curvature, the actual discounted sums, and optimality at every state against the entire feasible interval. Its parameter range is R > 1, 0 < β,δ,γ < 1, δ R^(1−γ) < 1 and a ≥ 0. This includes the disputed example. Equilibria in the formalization are pure. Look in GlobalStrictSaving.lean for the definitions of Market, actual and Equilibrium. Utility is c^d/d. Most comparisons are made after multiplying by d.

### Which statements to inspect

- Signs.lean, stationary_signs. This combines existence at every admissible return and floor, the exact condition for dissaving to be possible, the precise delay criterion for any saving, the equivalence of some saving and a rule that saves everywhere positive, the strict high-return conclusion for every rule, holding and the dichotomy at equality, and the availability of a rule that never increases wealth and reduces it somewhere at low returns.
- DelayPaths.lean, Detours.all_detours. This characterizes the existence of strict saving by comparison with every finite or infinite list of interim balances between one and the target. The initial self evaluates the whole list. This is a test of the parameters, without granting commitment in the game.
- Benchmark.lean, sharp_test. At and below the benchmark the formula uses only one candidate factor x. The explicit best delay appears as aim x delayCoefficient 1. In CompactWitness.lean, passesDelayTest instead requires the comparison at every intermediate balance. They use the same growthValue.
- TailOriginal.lean, preserve_tail. A strictly rising rule on a terminal interval, with a continuation satisfying the recursion, bound and continuity from above, can be preserved at and above the benchmark when admitting lower states. The conclusion preserves each original value and action at balances common to both domains.
- TwoDecisions.lean, uniform_two_periods. A single factor above one works over all positive starting states, all equilibria and all floors with given high-return preferences and return. StepDeviation.lean, strict_switch verifies the profitable change of target given indifference, for arbitrary continuation.

### Dependency map

| Modules under formal/ | Role |
| --- | --- |
| StrictSaving and GlobalStrictSaving | Actual values, ordering, propagation and strict growth at high returns. The theorem GlobalStrictSaving.global_strict_saving also displays its assumptions without the Market structure. |
| Deviation, CompactWitness, SavingTest, ReturnTest | Necessity of the delay comparison, including the discounted return restriction. |
| BlockData, BlockShape, BlockOptimal, BlockOrder, BlockValue, BlockSaving | A zero meeting a short list of scalar conditions gives a rule on all integer powers of its candidate multiplier, including every balance between powers. These files prove all action comparisons and agreement with the actual sum. |
| FirstZero, NormalizeGain, BendDerivative, BendEnergy, BendScalar, BendSlope, BendFactor, LowSaving | A successful test at a strictly low return supplies such a zero, including at an interior tangency. The scalar inequality in Lemma 6 has a separate Lean argument by finite differences and rescaling. |
| BoundaryFall, BoundaryStep, BoundaryTail, BoundarySaving and the HoldSpread modules | Holding is available, a fall is impossible and a single hold at positive wealth forces every positive state to hold at the benchmark. Section 11.4 describes the separate boundary proof. |
| TailData, VariableRatio, VariableStair | When a repeated block is unavailable at the benchmark, a sequence of changing multipliers works on the interval from one upwards. Each absolute increment between thresholds has a common positive lower bound. |
| TailChoice, TailValue, TailNear, TailClose, TailUnion, TailOriginal | Extend the rule toward zero. The local proof covers boundary ties and actions that spend nothing. The maximal extension and restoration of the actual sum complete the zero-floor case. |
| DrawData, DrawLimit, DrawSeed, DrawAdd, DrawLong, DrawFree, DrawAll, Proportional | Existence for every return. The positive-floor baseline uses the restricted optimization and restart argument of Cao and Werning. The proof of unrestricted incentives uses the tangent comparison in Section 5.3. |

The formalization leaves out the interpretation of the published equations, the general utility price argument, curvature at least one, uniqueness among proportional rules, comparative statics, the explicit curvature cutoff, the constants and rate in the two-decision inequality, and randomization. The written proof treats these questions. The numerical examples have separate rational certificates. Neither a kernel check nor a numerical certificate settles priority or whether this game fits any observed behavior.


## Provenance

The paper synthesizes existing private proofs in the economics of self-government project. The high-return proof, general price argument, delayed deposit test, return boundary, and right-limit construction originate in the equilibrium-saving research notes. The two-decision proof originates in the synthesis note “A uniform saving guarantee in two decisions”. The final section of the paper describes the contributions and published antecedents.

StrictSaving.lean, GlobalStrictSaving.lean, low_return_check.py and two_step.py are reproduced unchanged from those project materials. The manuscript, figures, additional formal modules, independent rational checks and archive were prepared with OpenAI Codex. This manuscript adds the extension toward smaller balances, the comparison with detours of every length, the argument for both quantitative guarantees from a state with a nondegenerate lottery, and independent proofs of several steps. BoundaryTail.lean adapts three private lemmas from StrictSaving.lean with attribution. Independent external review and priority assessment are outstanding.
