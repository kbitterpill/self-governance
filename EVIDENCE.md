# What each check establishes

[Back to the papers](README.md) · [Reproduce the examples](tools/check.py)

## Proofs and calculations

| Paper | Statement to inspect | What the evidence covers |
|---|---|---|
| The price of self-control | [Lean results](evidence/willpower/lean/PriceTheory.lean) and [exact calculations](evidence/willpower/README.md) | Lean verifies bounds on incentives and the binary flag formula. Exact linear programs reproduce the comparison between two monitoring systems. |
| Saving | [Market definitions](evidence/saving/formal/GlobalStrictSaving.lean), [strict_switch](evidence/saving/formal/StepDeviation.lean), [stationary_signs](evidence/saving/formal/Signs.lean) and [all_detours](evidence/saving/formal/DelayPaths.lean) | Interpreting the published counterexample, general utility, higher curvature, mixing among tied actions and numerical cutoffs require separate arguments or calculations. The formal game uses a deterministic rule for every balance. |
| Selection | [Selection.Horizons.adaptive_horizons](evidence/selection/src/Adaptive.lean) | The proof uses the discrete infimum over horizons. The equality with a marked Poisson problem is proved in the paper. The worst distribution may change with n. |
| Bitrades | [Bitrades.minimum_size](evidence/bitrades/lean/Bitrades.lean) and [Bitrades.sharp](evidence/bitrades/lean/Sharp.lean) | The classification of minimizers, the real-array theorem and further applications are written arguments. The bound is on the total number of words across both sides. |
| Restrictions | [Proof components and examples](evidence/restrictions/README.md) | Selected algebra, bounds and finite conversions have formal proofs. The general welfare characterization and sharp menu sizes depend on written reductions. |
| The Last Vice | [Exact eight-game comparison](evidence/vice/certificate.py) and [numerical equilibrium calculations](evidence/vice/README.md) | Theorems 2–4 are written proofs. The reopening interval assumes a particular order of control and permits indifference. |
| Repeated games | [Stage table](evidence/games/checks/two-people.json), [independent verifier](evidence/games/checks/verify_game.py) and [formal lemmas](evidence/games/lean/) | The reduction to the halting problem is a written argument. The worked example uses 193 rows and 136 columns. It illustrates the incentives in a smaller program. |
| Equal gains | [Honest.lean](evidence/gains/lean/Honest.lean) and [the finite upper-bound calculation](evidence/gains/check_disposal.py) | Lean covers feasibility, truthfulness and welfare of the construction. The sharp upper bound across item counts uses a written argument. |
| Saving ranges | [Proof, interval certificate and independent checks](evidence/ranges/README.md) | Theorem 1 gives arbitrarily many ranges. Integer inequalities check the example with ten ranges in the appendix. |
| Temporary patience | [Duration](evidence/patience/duration_check.py), [calendar](evidence/patience/calendar_check.py) and [random expiry](evidence/patience/hazard_check.py) | Integer intervals verify numerical inputs. The existence and optimality arguments are in the paper. |
| Completion prizes | [Two independent implementations and price checks](evidence/prize/README.md) | Both compute completion intervals. The graph reduction, complexity classifications and approximation bounds are written proofs. |
| Prisoner’s dilemma | [Thresholds and equilibrium incentives](evidence/dilemma/README.md) | Exact algebra and rational intervals establish the numerical crossings. The frontier and minimum counts use the arguments in Sections 1–10. |
| Saving forecasts | [Formal model](evidence/forecasts/formal/README.md) and [examples](evidence/forecasts/README.md) | Lean checks the forecast inequalities, numerical records, error bounds and several menu comparisons. The smooth examples and change in the direction of interest rates use written proofs. |
| Auction prices | [Formal optimization](evidence/prices/formal/README.md) and [price calculator](evidence/prices/README.md) | Lean checks the extremal profile, renewal equation and price constants. The transfer to finite markets, stability and inventory asymptotics are written proofs. |
| Random-order selection | [Policy calculations, exact inequalities and control bounds](evidence/order/README.md) | The code certifies the finite parts of the two-slot bound, independently enumerates five unequal offers, and bounds the control constant. The general policy guarantees use written proofs. |
| Four-dimensional walk counts | [Proof and six calculations](evidence/count/README.md) | Theorem 1 proves divergence along all lengths. The scripts test the counting identities, Fourier estimates and transfer argument on finite examples. |
| Critical bubble | [Proof and two calculations](evidence/bubble/README.md) | Corollary 1 proves divergence through dimension four. The checks cover the joining rule, omitted intersections and determinant cancellations. |
| Sign alternation | [Enumeration and graph checks](evidence/walks/README.md) | Two calculations agree on the first twelve coefficients. The proof for all lengths in sufficiently high dimensions uses the uniform estimates in Sections 2–5. |
| Competitive hiring | [Cutoff recursion and tail bounds](evidence/hiring/README.md) | The integer trace encloses the cutoffs through 16,384 employers. Two implementations bound the limiting constant. The equilibrium and asymptotic arguments are written proofs. |
| Equilibrium geometry | [Stage game and rational checks](evidence/curvature/README.md) | Exact calculations verify local incentive comparisons, supporting directions and drift signs. The continuation and curvature arguments are in the paper. |
| Counting vertices | [Latin arrays, rank and placement](evidence/vertices/README.md) | The scripts check finite replacements, support ranks, prescribed fractions and layouts. The uniform counting bounds are proved in the paper. |
| Table complexity | [Seven exact calculations](evidence/layers/README.md) | The checks cover the matching examples, dependence coefficients, graph identities and numerical inequalities used in the upper bound. The paper derives the growth rates and the bound for three rows. |
| The fourth place | [Timing and transfer calculations](evidence/fourth/README.md) | The two parts give written proofs for heterogeneous distributions. The discrete i.i.d. benchmark uses the existing Lean theorem. Five scripts test the timing examples and inequalities. |
| Three colors | [Graph construction](evidence/colors/README.md) | Independent reconstruction from the margins checks the affine encoding on 4,160 signed systems. The general reduction to three-way arrays is proved in the paper. |

## Reproduction

From the repository root, run `python3 -B tools/check.py`. This checks file integrity, cross-links, and numerical examples for all twenty-four papers, including the full finite bitrade enumeration. It requires Python 3.11 or later and no third-party packages. The examples use constructed inputs.

The [self-control](evidence/willpower/README.md), [saving](evidence/saving/README.md), [selection](evidence/selection/README.md), [bitrade](evidence/bitrades/README.md), [pricing](evidence/prices/formal/README.md) and [forecast](evidence/forecasts/formal/README.md) packages include Lean replay instructions. They use Lean 4.33.0 and Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`. The pricing and forecast formalizations were replayed for v1.1.0. Earlier proofs retain their original verification records. The hiring checks use the stored trace. To regenerate it, use the [C++17 instructions](evidence/hiring/README.md). Optional symbolic, optimization and C++ checks are described alongside each paper.

Build the papers with Tectonic 0.17.0 from the repository root. The commands below place the outputs in a separate build folder.

```sh
mkdir -p build
(cd evidence/willpower && tectonic --untrusted -o ../../build willpower.tex)
(cd evidence/saving && tectonic --untrusted -o ../../build stationary-saving.tex)
(cd manuscripts/selection && tectonic --untrusted -o ../../build every-capacity.tex)
(cd evidence/bitrades && tectonic --untrusted -o ../../build main.tex)
(cd evidence/restrictions && tectonic --untrusted -o ../../build restrictions.tex)
(cd evidence/vice && tectonic --untrusted -o ../../build vice.tex)
(cd evidence/games && tectonic --untrusted -o ../../build games.tex)
(cd evidence/gains && tectonic --untrusted -o ../../build gains.tex)
(cd evidence/ranges && tectonic --untrusted -o ../../build ranges.tex)
(cd evidence/patience && tectonic --untrusted -o ../../build patience.tex)
(cd evidence/prize && tectonic --untrusted -o ../../build prize.tex)
(cd evidence/dilemma && tectonic --untrusted -o ../../build dilemma.tex)
(cd evidence/forecasts && tectonic --untrusted -o ../../build forecasts.tex)
(cd evidence/prices && tectonic --untrusted -o ../../build prices.tex)
(cd evidence/order && tectonic --untrusted -o ../../build order.tex)
(cd evidence/count && tectonic --untrusted -o ../../build count.tex)
(cd evidence/bubble && tectonic --untrusted -o ../../build bubble.tex)
(cd evidence/walks && tectonic --untrusted -o ../../build walks.tex)
(cd evidence/vertices && tectonic --untrusted -o ../../build vertices.tex)
(cd evidence/hiring && tectonic --untrusted -o ../../build hiring.tex)
(cd evidence/curvature && tectonic --untrusted -o ../../build curvature.tex)
(cd evidence/layers && tectonic --untrusted -o ../../build layers.tex)
(cd evidence/fourth && tectonic --untrusted -o ../../build fourth.tex)
(cd evidence/colors && tectonic --untrusted -o ../../build colors.tex)
```

## Research process and attribution

[@kbitterpill](https://x.com/kbitterpill) directed the questions, priorities and comparisons across the research program. GPT‑6.3 Astra led the development of the models, proofs and computational checks, with additional contributions from Claude and Gemini. Claude developed the initial model for *The Last Vice* and the original cost representation in *The Price of Self-Control*. Codex developed the two-task comparison at finite stakes and the repeated-game construction. Gemini’s earlier two-place comparison motivated the scheduled cutoff analysis. OpenAI Codex developed the formalizations for auction pricing and saving forecasts and prepared the manuscripts for publication. The competitive hiring paper proves uniqueness and symmetry for any number of employers and quantifies the effect of disclosure. Codex reconstructed these results from a summary of an earlier derivation and the model of Bei and Zhang. Claude identified the pattern of multiple saving ranges, and Codex developed the unboundedness proof.

An earlier selection calculation missed unused offers when exactly k successes had occurred. The current manuscript explains the correction and the formal sources account for the missing term. The restriction paper credits earlier work on harmful partial commitment and mistaken predictions of temptation frequency. Corrections should identify the affected version and statement so they can be checked against the original argument.
