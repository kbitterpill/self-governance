# The Size and Structure of Minimum 1-Perfect Bitrades in Hamming Graphs

This is the source and verification package for the anonymous preprint. It contains the article, its LaTeX source, a Lean 4 verification of the minimum-size result and an independent finite enumeration in Python. The article's methodology paragraph describes the contribution of OpenAI Codex (GPT-6). The source contains the entire bibliography inline.

## The precise claim checked by Lean

In a Hamming space, count the coordinates at which two words disagree. At each word, the closed radius-one ball contains that word and every word at distance one. The two finite sets in the input must be nonempty and disjoint. Each ball must contain the same number of elements from both, at most one from either.

| Declaration | Content |
|---|---|
| `Bitrades.Perfect` in [Bitrades.lean](lean/Bitrades.lean) | The closed-ball definition using filtered finite sets |
| `Bitrades.minimum_size` | Any such pair at length qr + 1 and alphabet size q has at least 2(q!)^r words in total |
| `Bitrades.Perfect.equal_card` in [Sharp.lean](lean/Sharp.lean) | Equal cardinalities of the two sides |
| `Bitrades.length_iff` | For n ≥ 3 and q ≥ 2, existence is equivalent to n = qr + 1 for an integer r ≥ 1 |
| `Bitrades.sharp` | The least possible total size at length qr + 1 is 2(q!)^r for every q ≥ 2, r ≥ 1 |

The upper bound constructs the signed permutation product of Mogilnykh and Solov’eva. The theorem quantifies over finite sets on the conventional coordinate set Fin (qr + 1) and alphabet Fin q. The source explicitly relates the distance to mathlib's Hamming distance. In the lower bound, rational-valued arrays suffice for the two signed indicator functions. Orthogonal splitting proves the estimate for the occupied letters with no dependence on an unproved spectral theorem.

**Scope.** The verification does not include the characterization of all equality cases, Theorem B for general real arrays, or either corollary. Those arguments require ordinary mathematical review. No computation certifies priority.

## Reproduce the check

The project specifies Lean 4.33.0 and mathlib commit `db584cd6d46c92f209a44c0f1c829460d327499d`. The manifest pins the transitive dependencies. With Lean's version manager Elan, Git and Lake installed, use the following commands from the package root. The initial setup needs internet access to retrieve the open-source dependencies or a compatible local cache.

~~~sh
cd lean
lake exe cache get
lake build Sharp
lake env leanchecker --fresh -v Sharp
~~~

For a smaller mathlib download, replace the cache command with the following, keeping the other commands.

~~~sh
lake exe cache get Mathlib.Data.Fintype.Pi Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Algebra.BigOperators.Field Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.NormNum Mathlib.Data.Fintype.BigOperators Mathlib.Data.Nat.Factorial.BigOperators Mathlib.Tactic.GCongr Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.GroupTheory.Perm.Sign Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Option Mathlib.InformationTheory.Hamming
~~~

In a fresh build the four axiom queries at the ends of the files should each list only `propext`, `Classical.choice` and `Quot.sound`. The final command replays declarations through the Lean kernel in a new environment. It uses the same Lean implementation. This check is distinct from an independently implemented kernel and from a human check of the statement.

## Check finite examples

From the package root, using Python 3.10 or later without optimized mode, run

~~~sh
python3 -B bitrade_checks.py --full
~~~

This script generates the permutation construction, visits the neighbourhood of each word and checks the two covered sets of centres for equality and for duplicates on a given side. For q = 5 and r = 2 it finds 14,400 words on each side of the closed-ball construction, covering the same 648,000 centres. The enumeration is optional. The proof does not rely on it.

## Build the article

Compile [main.tex](main.tex) with a standard LaTeX installation including the AMS packages and hyperref. For example, run `tectonic main.tex`. Multiple passes resolve the theorem references. Compiling the article does not run the formalization or any auxiliary scripts.

[The survey](https://doi.org/10.26493/2590-9770.1404.61e) labels the question Problem 5.6. In the [preprint](https://arxiv.org/pdf/2102.11142#page=17) it is Problem 4.
