# The Economics of Self-Governance

[Read the eight preprints and try the examples](https://kbitterpill.github.io/self-governance/) · [Download v1.0.0](https://github.com/kbitterpill/self-governance/releases/tag/v1.0.0) · [Proofs and verification](EVIDENCE.md)

## Three published questions answered

| Published question | What we prove |
|---|---|
| **Online selection.** Is the worst guarantee against hindsight reached only in the limit as the number of offers grows? [Jiang, Ma & Zhang, §1.2](https://arxiv.org/pdf/2205.00588#page=6) | **Yes, for every capacity.** [Fang](https://hexagonmath.org/2612.00548v1) proved the two-choice case. With *k* choices among *n* independent offers from one known distribution, the worst-case ratio beats its limit by at least **0.004√k / n** for *n* ≥ *k*. [Paper](papers/selection.pdf) · [Lean proof](evidence/selection/README.md) |
| **Truthful fair division.** Can a rule that divides every good between two people guarantee more than 50% of the best total value, however many goods there are? [Han et al., Question 2](https://www-cs.stanford.edu/people/hongyang/strategy_proof_allocation.pdf#page=3) | **The best possible guarantee is 82.84%** (rounded). That is **15.07 percentage points** above [Cheung’s 67.776% partial-allocation guarantee](https://arxiv.org/pdf/1604.05243#page=11). Our rule assigns every good and gives both people equal gains over an even split. [Paper](papers/gains.pdf) · [Lean proof of the rule](evidence/gains/lean/Honest.lean) · [Written upper bound](papers/gains.pdf#page=3) |
| **Coding theory.** How small can two disjoint word lists be if every one-letter search finds one match in each or none in either? [Sotnikova & Valyuzhenich, Problem 4](https://arxiv.org/pdf/2102.11142#page=17) (published as 5.6) | **The known construction is optimal.** For *q* letters and length *qr* + 1, the minimum is **2(q!)<sup>r</sup>** words in total. The new cases are *q* ≥ 5 and *r* ≥ 2. For 11 positions and five letters, that means **28,800**. [Paper](papers/bitrades.pdf) · [Lean proof](evidence/bitrades/README.md) |

## A stronger theorem about saving

[Cao and Werning, *Econometrica* (2018), §4.5](https://faculty.georgetown.edu/dc448/SavingDissavingHyperbolic.pdf#page=16) proposed a counterexample to show why their high-return theorem needed an extra restriction on preferences. **One extra dollar makes a different choice strictly better.** A separate proof removes the restriction. Above their return threshold, every positive balance grows in every pure stationary equilibrium of the model, even when utility is nearly linear. [Paper, p. 4](papers/saving.pdf#page=4) · [Worked example](#saving-and-the-extra-dollar) · [Lean and numerical checks](evidence/saving/README.md)

## Four more findings

- **[Repeated games](papers/games.pdf#page=2).** Even when both players see every move, no algorithm can always estimate a player’s best exact equilibrium payoff within **0.02** in the family we construct. The proof separates **0.65** from **at most 0.60** by encoding the halting problem. [Construction and verifier](evidence/games/README.md)
- **[Temporary patience](papers/patience.pdf#page=3).** In one economy, three decisions of greater patience cut the time to a saving goal from **38 decisions to 4**. A permanent increase makes the goal unreachable. [Duration checks](evidence/patience/README.md)
- **[Paid restrictions](papers/restrictions.pdf#page=2).** Blocking two temptations can hurt even when either block alone helps. A forecast gain of **1.2 points** becomes an actual loss of **4.2**. The paper gives an exact test for when voluntary purchases are safe. [Proofs and example](evidence/restrictions/README.md)
- **[The Last Vice](papers/vice.pdf#page=4).** Which reward you guarantee can determine whether someone quits. In an eight-game example, guaranteeing the first reward removes **one game**. Guaranteeing the last removes **all eight**. [Exact calculation](evidence/vice/certificate.py)

Lean is a proof assistant that checks mathematical arguments by computer. The [evidence guide](EVIDENCE.md) identifies exactly which statements it checks, which use written proofs and which examples you can reproduce.

## Saving and the extra dollar

The proposed rule in equation (8) picks the same amount to leave for tomorrow across a range of starting balances. Start with $100. A 4% return leaves $104 to divide. Amounts below are rounded.

| Start with | Spend today if leaving $97.75 | Spend today if leaving $100 | Preferred choice |
|---|---:|---:|---|
| $100 | $6.25 | $4.00 | A tie |
| $101 | $7.29 | $5.04 | Leave $100 |

The future benefit of leaving $100 instead of $97.75 is identical in both rows. Giving up $2.25 today hurts less in the second row. The larger balance now wins, but the original rule still picks the smaller one. [Try changing the starting balance](https://kbitterpill.github.io/self-governance/#top).

Leaving $100 out of $101 still reduces wealth. That is why the deviation alone cannot establish the stronger saving theorem. The [separate proof](papers/saving.pdf) rules out every falling policy above the benchmark for strictly increasing, strictly concave, continuously differentiable utility. The rule depends only on current wealth, which has no upper bound. [Lean checks](evidence/saving/formal/Signs.lean) the pure stationary case with power utility and curvature between zero and one.

## Competing with hindsight

You have three vacancies and must accept or reject each applicant immediately. Your rival sees every score before choosing. How large a share of your rival’s expected total can you guarantee?

The offers are independent draws from the same known distribution, with nonnegative values and a finite positive mean. [Earlier work](https://evidencepress.org/releases/iid-multiunit-prophet-limits/) characterized the limiting guarantee. That left open whether some finite pool might be even harder. [Theorem 1](papers/selection.pdf#page=2) rules this out, whatever the number of vacancies. Lean checks the discrete comparison. The link to the continuous-time limit is a written proof. Whether adding one more offer always lowers the guarantee remains open.

## Dividing goods without money

Two people value different days in the same studio. Each assigns a total value of one across all days. The rule must give neither person a reason to lie. An even split can waste half the potential value if the two people want completely different days.

Our rule can jump when their reports tie on a good. That is how it escapes the [50% ceiling for smooth full-allocation rules](https://www.rupertfreeman.com/wagering-fair-division-journal-full.pdf#page=16). The exact guarantee is **2(√2 − 1)** for normalized additive values and divisible goods. Lean checks [the construction](evidence/gains/README.md). The [upper bound](papers/gains.pdf#page=3) is a written proof that no truthful rule can guarantee more across all item counts, even if it can leave goods unassigned.

## Indistinguishable word lists

A search returns a word and all words differing in one position. The two nonempty lists must each contribute exactly one match or both contribute none. Mathematicians call such a pair a *1-perfect bitrade*.

[Mogilnykh and Solov’eva](https://arxiv.org/abs/1912.09089) built lists of the proposed size. The [survey](https://arxiv.org/pdf/2102.11142#page=18) explains why an earlier lower-bound argument stops working at five letters. Our proof uses the extra constraint that a search can never return two words from one list. Lean checks both the lower bound and the construction. The [paper](papers/bitrades.pdf) also proves by hand that all smallest pairs are equivalent up to relabeling, rearranging positions and swapping the lists.

## Computing the best agreement

The players move simultaneously and can each randomize privately. Their actions become public after each round. The discount factor stays fixed at 1/16. Only two entries in one player’s payoff table vary. A reliable estimate within 0.02 would tell whether an arbitrary encoded program halts. The [proof](papers/games.pdf#page=2) uses large finite action sets. The two-by-two case remains open.

An [independent verifier](evidence/games/README.md) checks every unilateral move in a worked example with twelve instructions. The general reduction to the halting problem is a written argument.

## What happens when patience expires?

A saver starts at 145 and wants to get above 159.50. Raising the weight on future utility from 0.13 to 0.141 for three decisions makes the goal attainable in four. Why can extending the treatment forever defeat it? More patient successors make an unscheduled withdrawal less costly, weakening today’s incentive to stay on plan.

Here a future self can respond differently depending on how the saver reached a balance. In the first saving paper, the same balance always leads to the same decision. [Compare the plans](papers/patience.pdf#page=3).

## The price of blocking two distractions

One block can prevent a ten-point loss. The second can divert the buyer to an alternative that costs eighteen extra points. The buyer puts the chance of that switch at 10%. The true chance in the example is 40%. After a one-point fee, that forecast error costs **5.4 points** in expected value.

The [general result](papers/restrictions.pdf) characterizes which forecast errors make every accepted purchase safe on average. When money has a common value, four options suffice to expose any failure of the test. Without that assumption, five can be necessary.

## The last vice

You delete a game on Sunday in exchange for Monday morning off. On Monday the game is already gone. What stops you from reneging on the promised break?

The option to reinstall can give you a reason to keep the promise. For a range of reopening costs, permanent abstinence is sustainable even though the option goes unused. Make the lock too hard to undo and nobody agrees to close it. [The paper](papers/vice.pdf) derives the incentive condition connecting this result to the eight-game example.

## Reproduce and challenge the results

Download [the first edition](https://github.com/kbitterpill/self-governance/releases/tag/v1.0.0) and run `python3 -B tools/check.py` in the extracted directory with Python 3.11 or later. This checks the files, links and numerical examples offline. [EVIDENCE.md](EVIDENCE.md) gives separate instructions for replaying the Lean proofs.

Curated by [@kbitterpill](https://x.com/kbitterpill) · December 2026. GPT‑6.3 Astra, Claude and Gemini contributed to the research. AI agents developed mathematical arguments, wrote code and text, and challenged one another’s work. The individual manuscripts describe their contributions.

[Report a correction](https://github.com/kbitterpill/self-governance/issues) with the paper, statement and step in question. A counterexample or earlier reference is especially helpful.
