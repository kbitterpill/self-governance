# The Economics of Self-Governance

**[Six working papers](#papers)** · Curated by [@kbitterpill](https://x.com/kbitterpill) · December 2026 · [Verification and AI contributions](EVIDENCE.md)

What makes a promise to yourself credible when your future self can change the plan? Three papers study saving, temptation and the value of commitment. Three related papers address optimal selection, repeated games and coding theory.

Each preprint comes with source files and a guide to the evidence.

## Papers

| Question | Manuscript | What you can check |
|---|---|---|
| Must someone who favors the present save at sufficiently high returns? | [Saving and Dissaving under Present Bias](papers/saving.pdf) | [Numerical certificates and formal classification](evidence/saving/README.md) |
| When does a buyer lose the most by having to decide on the spot? | [A Uniform Horizon Bound for Multi-Choice Prophet Inequalities](papers/selection.pdf) | [Lean theorem and proof replay](evidence/selection/README.md) |
| How small can two word lists be if no one-letter test can tell them apart? | [The Size and Structure of Minimum 1-Perfect Bitrades in Hamming Graphs](papers/bitrades.pdf) | [Formal minimum and finite enumeration](evidence/bitrades/README.md) |
| Can someone benefit from every single restriction they buy and still lose from a bundle? | [The Welfare Effects of Partial Commitment under Forecast Errors](papers/restrictions.pdf) | [Example, bounds and proof scope](evidence/restrictions/README.md) |
| Why can a reversible restriction help someone quit for good? | [The Last Vice](papers/vice.pdf) | [Payment schedules and reopening costs](evidence/vice/README.md) |
| Can anyone compute the best agreement when both players see every move? | [Computing Optimal Equilibrium Payoffs in Two-Player Repeated Games](papers/games.pdf) | [Game generator and independent verifier](evidence/games/README.md) |

## Saving and the extra dollar

[Cao and Werning (2018), section 4.5](https://faculty.georgetown.edu/dc448/SavingDissavingHyperbolic.pdf#page=16) ask whether their theorem needs a restriction on how fast the value of extra consumption declines. Their proposed exception prescribes the same amount for tomorrow across a whole range of starting balances.

Take the step beginning at $100. A 4% return leaves $104 to divide. Amounts below are rounded.

| Start with | Spend today if leaving $97.75 | Spend today if leaving $100 | Preferred choice |
|---|---:|---:|---|
| $100 | $6.25 | $4.00 | A tie |
| $101 | $7.29 | $5.04 | Leave $100 |

In both rows the future benefit of leaving the higher balance is the same. Giving up about $2.25 today hurts less in the second row. The original rule still picks the smaller balance. The [two-line proof on page 4](papers/saving.pdf#page=4) explains why that choice fails.

Even $100 is less than $101. A separate argument rules out **all** falling policies above the benchmark in the stated setting. This strengthens the published theorem. It assumes that the same wealth always leads to the same decision and that wealth has no upper bound. [The formalization](evidence/saving/formal/Signs.lean) treats pure stationary equilibria with power utility and curvature between zero and one.

## Competing with hindsight

You have three vacancies and must accept or reject each applicant immediately. A rival sees every score before deciding. Which number of applicants puts you at the greatest disadvantage?

[Jiang, Ma and Zhang, section 1.2](https://arxiv.org/pdf/2205.00588#page=6) ask whether the worst guarantee is approached in the limit. [Earlier work](https://evidencepress.org/releases/iid-multiunit-prophet-limits/) characterized the limit. [Fang](https://hexagonmath.org/2612.00548v1) treated two choices. Our bound covers **every capacity** when offers are independent draws from one known distribution with positive finite mean and nonnegative values.

For n offers and k places, n at least k, the worst expected share of hindsight exceeds the limiting worst share by at least 0.004 times the square root of k divided by n. The formal proof covers the discrete comparison. The identification with the Poisson limit is a written proof. Whether each successive horizon makes the guarantee worse for all capacities remains open.

## Indistinguishable word lists

Imagine a lookup that finds a word and every word differing from it in one position. It must return either one match from each of two lists or none from either. The lists must be nonempty and disjoint.

[Problem 4 in the survey preprint](https://arxiv.org/pdf/2102.11142#page=17) asks for the minimum combined size. [Mogilnykh and Solov’eva](https://arxiv.org/abs/1912.09089) supplied a construction. The new lower bound matches it. With eleven positions and five letters there must be at least **28,800 words** in all. Lean checks the general minimum. Classification of every case attaining it is a separate written argument.

## The price of blocking two distractions

One block prevents a loss of ten points. A second can divert the buyer to an alternative that costs eighteen extra points. The buyer knows these consequences but misjudges how often the second situation occurs. At a price of one point, the bundle appears to gain 1.2 points and actually loses 4.2 on average.

Harm from partial commitment is already known. The paper characterizes which forecast errors are safe for every paid restriction a buyer would accept. Four options suffice to exhibit failure when money has a common value. Without that assumption, five can be necessary. [The worked example](papers/restrictions.pdf#page=2) explains the distinction.

## The last vice

You delete a game on Sunday in exchange for Monday morning off. On Monday the game is already gone. What stops you from reneging on the promised break?

If you can reinstall it, you can make breaking the promise costly. In the model, there is a range of reopening costs for which an agreement supports quitting for good. The option to return goes unused. Make the lock too hard to undo and nobody agrees to close it.

An outside guarantee also works. With eight games, guaranteeing the first reward removes one game. Guaranteeing only the last reward can remove all eight. [Table 1](papers/vice.pdf#page=4) gives the schedule. The paper derives the common incentive condition behind both results.

## Computing the best agreement

Imagine two partners who observe every move, know the rules and can randomize privately. Is there an algorithm that always comes within a small tolerance of the best payoff one of them can sustain?

[Theorems 1 and 2](papers/games.pdf#page=2) give a negative answer for general finite action sets. The construction encodes a program in two payments. Distinguishing a value of 0.65 from one at most 0.60 would decide whether the program halts. The incentive constraints must hold exactly.

[Try the finite example](evidence/games/README.md). An independent verifier checks every unilateral move at each of twelve instructions. Two unused payments change whether a deviation pays even though the path itself earns exactly the same amount.

## Reproduce and challenge the results

Run `python3 -B tools/check.py` with Python 3.11 or later. It uses the standard library and requires no network access. [EVIDENCE.md](EVIDENCE.md) separates numerical checks, written arguments and Lean proofs. Open [index.html](index.html) in a browser from the downloaded repository to try the examples.

The research program used GPT‑6.3 Astra, Claude and Gemini. AI agents developed mathematical arguments, wrote code and text, and challenged one another’s work. The individual manuscripts describe their own contributions. A useful correction identifies a paper, statement, disputed step or missing reference and, where possible, an example that reproduces the issue.
