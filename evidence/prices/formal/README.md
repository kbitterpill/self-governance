# What the Lean development proves

Lean 4.33.0 and Mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d. All theorems are in the PriceGrid namespace. The output of the verification run is in verification.txt.

- Renewal.lean constructs the normalized one-dimensional function f using successive integrating factors. It proves strict monotonicity and the derivative relation up to the horizon. The first argument of H is the horizon to which the continuation is constructed.
- Upper.lean defines the admissible decreasing profiles Good, partitions Plan with left endpoint zero and any final endpoint up to one, their rectangle sum score, and the supremum worst over all q-block lists. The name worst refers to the strongest list against the profile, so scores are maximized. Its upper theorem uses a single random shift and change of variables.
- Profile.lean constructs the continuous adversarial profile using the clipped inverse rank, proves its monotonicity and gives a concave potential for pricing the contribution of each block.
- Equalizer.lean proves the matching upper bound on every possible list against that adversary. The shifted_eq_max theorem proves that every common shift maximizes the score. The sharp theorem gives an upper bound for every monotone profile, together with attainment by a continuous profile. This uses the second proof in Section 7 of the main text.
- PriceConstant.lean proves uniformRenewal, ratio_eq, share_eq, two_ratio and three_ratio. The definition ratio is exactly one plus the supremum of missed area over the left-continuous profiles in Proposition A.1 of [Jin and Li](https://arxiv.org/pdf/2611.29933#page=25). The proof includes the q=0 case. At zero we permit any compatible monotone extension since neither area nor score depends on the value there.

The formal statement is about the approximation constant. The reduction from auction models to this constant, uniqueness of the profile, stability, finite stock results and all results of the second paper are written mathematics.

## Replay

With Lean and leanchecker 4.33.0 on PATH, point LEAN_PATH to the library directories of a Mathlib checkout built at the revision above. From this folder, for example, set MATHLIB_ROOT to the local checkout and use

~~~sh
export LEAN_PATH="$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)"
sh replay.sh
~~~

The script copies these five sources to an isolated build directory, compiles each with Lean, runs a replay of the five modules, then replays the last module including all imported constants in a fresh kernel. The latter step can take several minutes. The axiom reports contain only propext, Classical.choice and Quot.sound.
