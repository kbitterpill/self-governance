# What each check establishes

[Back to the papers](README.md) · [Reproduce the examples](tools/check.py)

## Claims and limits

| Paper | Statement to inspect | What remains outside the formal proof |
|---|---|---|
| Saving | [Market definitions](evidence/saving/formal/GlobalStrictSaving.lean), [strict_switch](evidence/saving/formal/StepDeviation.lean), [stationary_signs](evidence/saving/formal/Signs.lean) and [all_detours](evidence/saving/formal/DelayPaths.lean) | Interpreting the published counterexample, general utility, higher curvature, mixing among tied actions and numerical cutoffs require separate arguments or calculations. The formal game uses a deterministic rule for every balance. |
| Selection | [Selection.Horizons.adaptive_horizons](evidence/selection/src/Adaptive.lean) | The proof uses the discrete infimum over horizons. The equality with a marked Poisson problem is proved in the paper. The worst distribution may change with n. |
| Bitrades | [Bitrades.minimum_size](evidence/bitrades/lean/Bitrades.lean) and [Bitrades.sharp](evidence/bitrades/lean/Sharp.lean) | The classification of minimizers, the real-array theorem and further applications are written arguments. The bound is on the total number of words across both sides. |
| Restrictions | [Proof components and examples](evidence/restrictions/README.md) | Selected algebra, bounds and finite conversions have formal proofs. The general welfare characterization and sharp menu sizes depend on written reductions. |
| The Last Vice | [Exact eight-game comparison](evidence/vice/certificate.py) and [numerical equilibrium calculations](evidence/vice/README.md) | Theorems 2–4 are written proofs. The reopening interval assumes a particular order of control and permits indifference. |
| Repeated games | [Stage table](evidence/games/checks/two-people.json), [independent verifier](evidence/games/checks/verify_game.py) and [formal lemmas](evidence/games/lean/) | The reduction to the halting problem is a written argument. The worked example uses 193 rows and 136 columns. It illustrates the incentives in a smaller program. |
| Equal gains | [Honest.lean](evidence/gains/lean/Honest.lean) and [the finite upper-bound calculation](evidence/gains/check_disposal.py) | Lean covers feasibility, truthfulness and welfare of the construction. The sharp upper bound across item counts uses a written argument. |
| Temporary patience | [Duration](evidence/patience/duration_check.py), [calendar](evidence/patience/calendar_check.py) and [random expiry](evidence/patience/hazard_check.py) | Integer intervals verify numerical inputs. The existence and optimality arguments are in the paper. |

## Reproduction

From the repository root, run `python3 -B tools/check.py`. This checks file integrity, cross-links, and numerical examples for all eight papers, including the full finite bitrade enumeration. It requires Python 3.11 or later and no third-party packages. The examples use constructed inputs.

Lean replay is a separate step. The packages for [saving](evidence/saving/README.md), [selection](evidence/selection/README.md) and [bitrades](evidence/bitrades/README.md) give their exact instructions. They use Lean 4.33.0 and Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`. Formal claims draw on the original project checks. This edition reran the numerical checks and preserved the formal sources. It did not repeat every Lean build. In particular, the [saving log](evidence/saving/formal/verification.txt) and [selection log](evidence/selection/verification.txt) come from the original development.

The manuscript sources are [saving](evidence/saving/), [selection](manuscripts/selection/), [bitrades](evidence/bitrades/), [restrictions](evidence/restrictions/), [The Last Vice](evidence/vice/), [repeated games](evidence/games/), [equal gains](evidence/gains/) and [temporary patience](evidence/patience/). To compile a paper with Tectonic 0.17.0, run the corresponding command from the repository root. LaTeX dependencies must be available locally or through Tectonic. Use a temporary build directory so that the checked files stay unchanged.

```sh
mkdir -p build
(cd evidence/saving && tectonic --untrusted -o ../../build stationary-saving.tex)
(cd manuscripts/selection && tectonic --untrusted -o ../../build every-capacity.tex)
(cd evidence/bitrades && tectonic --untrusted -o ../../build main.tex)
(cd evidence/restrictions && tectonic --untrusted -o ../../build restrictions.tex)
(cd evidence/vice && tectonic --untrusted -o ../../build vice.tex)
(cd evidence/games && tectonic --untrusted -o ../../build games.tex)
(cd evidence/gains && tectonic --untrusted -o ../../build gains.tex)
(cd evidence/patience && tectonic --untrusted -o ../../build patience.tex)
```

## Research process and attribution

[@kbitterpill](https://x.com/kbitterpill) directed the questions, priorities and comparisons across the research program. GPT‑6.3 Astra, Claude and Gemini contributed across the program. AI agents proposed models, developed proofs and counterexamples, wrote software and manuscripts, and reviewed earlier drafts. Claude developed the original model of The Last Vice. Codex developed the repeated-game construction and prepared both manuscripts. See the individual preprints for the division of work.

An earlier selection calculation missed unused offers when exactly k successes had occurred. The current manuscript explains the correction and the formal sources account for the missing term. The restriction paper credits earlier work on harmful partial commitment and mistaken predictions of temptation frequency. Corrections should identify the affected version and statement so they can be checked against the original argument.
