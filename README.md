# The Economics of Self-Governance

## [Explore the interactive site ↗](https://kbitterpill.github.io/self-governance/)

**Which promises to yourself can you keep?** A person who makes a plan today may want to revise it tomorrow. The economics of self-governance asks how rewards, information and the right to change a decision determine which plans survive.

The collection includes eight papers on self-control and sixteen on game theory, market design and mathematics.

[Selected results](#selected-results) · [The divided self](#the-divided-self) · [Game theory](#cooperation-and-game-theory) · [Market design](#market-design-and-online-decisions) · [Mathematics](#mathematics) · [14 questions from the literature](#published-questions-answered)

## Selected results

- [**Self-avoiding walks in four dimensions**](papers/count.pdf). Let $c_n$ count the *n*-step nearest-neighbor walks from the origin that never revisit a site, and let $\mu$ be the exponential growth constant. In [five or more dimensions](https://doi.org/10.1007/BF02099530), $c_n/\mu^n$ converges to a finite positive constant. **In four dimensions it tends to infinity.** [Critical bubble proof](papers/bubble.pdf#page=12) · [Interactive examples](https://kbitterpill.github.io/self-governance/#count)
- **[Saving under present bias](papers/ranges.pdf)**. [Bernheim, Ray and Yeltekin](https://debrajray.com/wp-content/uploads/2017/12/BernheimRayYeltekin2.pdf#page=19) ask whether a single wealth threshold separates saving from spending down. **There is no upper bound on the number of separate saving ranges.** Between them, every equilibrium requires assets to fall. [Ten ranges in one economy](https://kbitterpill.github.io/self-governance/#ranges)
- **[The price of self-control](papers/willpower.pdf)**. A fixed willpower budget, linear costs and rising marginal costs emerge from one model of self-control. Two monitoring systems can cost exactly the same for either task alone. When the tasks share a reward, **the cheaper system depends on the size of that reward**. [Compare the two rules](https://kbitterpill.github.io/self-governance/#willpower)
- **[Multi-choice prophet inequalities](papers/selection.pdf)**. For **every capacity**, the worst-case guarantee with finitely many i.i.d. offers strictly exceeds its infinite-horizon limit. This answers [Jiang, Ma and Zhang, §1.2](https://arxiv.org/pdf/2205.00588#page=6). [Lean proof](evidence/selection/README.md)
- **[Truthful fair division](papers/gains.pdf)**. For two agents with normalized additive values, a truthful rule for divisible goods guarantees **82.84% of optimal total value**, up from [67.776%](https://arxiv.org/pdf/1604.05243#page=11). It allocates every good without transfers. The bound is sharp. [Construction](evidence/gains/lean/Honest.lean) · [Example](https://kbitterpill.github.io/self-governance/#gains)

[![Explore the papers and interactive examples, including a saving decision at balances of $100 and $101.](preview/reader.png)](https://kbitterpill.github.io/self-governance/)

[Download all 24 papers and code](https://github.com/kbitterpill/self-governance/releases/download/v1.3.0/self-governance-twenty-four-preprints.zip) · [Proofs and verification](EVIDENCE.md) · [Release notes](https://github.com/kbitterpill/self-governance/releases/tag/v1.3.0)

## Behavioral economics and self-control

### The divided self

Suppose you promise yourself Monday morning off if you delete a game on Sunday. Once the game is gone, why honor the promise?

[**The Last Vice**](papers/vice.pdf) models this exchange as a repeated bargain. A planner controls rewards and a doer controls consumption. The option to reinstall the game gives the planner a reason to pay. Making reversal harder initially lowers the cost of permanent abstinence. **Beyond a sharp threshold, no agreement can sustain it.** In the model, the doer deletes one of eight phone games if the first reward is guaranteed, and all eight if the last is guaranteed. [Try the example](https://kbitterpill.github.io/self-governance/#the-divided-self) · [Reversal theorem](papers/vice.pdf#page=5)

[**The Price of Self-Control**](papers/willpower.pdf) asks what happens when compliance is hard to observe. A rule can deter lapses by withholding a reward after a warning. False alarms make the rule costly even when followed. We characterize which self-control costs arise from a fixed monitoring system as the value of the reward changes. [Theorem 1](papers/willpower.pdf#page=3) · [Lean and numerical checks](evidence/willpower/README.md)

The other six papers study the consequences of present bias and mistaken beliefs for saving, demand for commitment and the design of incentives.

### Saving and wealth

[**How Many Times Can Saving Disappear?**](papers/ranges.pdf) answers [Bernheim, Ray and Yeltekin’s single-threshold question](https://debrajray.com/wp-content/uploads/2017/12/BernheimRayYeltekin2.pdf#page=19). With constant returns and fixed preferences, even a small increase in wealth can make saving impossible and a further increase can restore it. For any positive integer *m*, we construct an economy with at least *m* separate saving ranges in an arbitrarily narrow proportional band of wealth. [Theorem 1](papers/ranges.pdf#page=2) · [Interval certificate](evidence/ranges/README.md)

[**Saving and Dissaving under Present Bias**](papers/saving.pdf) removes the curvature restriction from [Cao and Werning’s high-return theorem](https://faculty.georgetown.edu/dc448/SavingDissavingHyperbolic.pdf#page=16). Above their return threshold, every pure stationary equilibrium exhibits strict saving at every positive wealth level.

Cao and Werning’s proposed counterexample prescribes the same next balance over a range of balances. A [two-line argument](papers/saving.pdf#page=4) shows why a saver just above the lower endpoint prefers to leave more. [The extra-dollar example](https://kbitterpill.github.io/self-governance/#top) · [Lean and numerical checks](evidence/saving/README.md)

### Commitment, beliefs and incentives

- [**The Welfare Effects of Partial Commitment under Forecast Errors**](papers/restrictions.pdf). We characterize when every accepted restriction weakly improves welfare net of fees. With a common monetary scale, four options suffice to exhibit a violation. Four is sharp. [Example](https://kbitterpill.github.io/self-governance/#restrictions)
- [**If Patience Has an End Date**](papers/patience.pdf). In the same economy a saving target is attainable for every announced finite treatment duration and unattainable under permanent treatment. Three periods of greater patience cut the minimum time from **38 decisions to four**. [Duration calculator](https://kbitterpill.github.io/self-governance/#patience)
- [**What Did the Household Expect to Save?**](papers/forecasts.pdf). The first purchase implies that the household expected to have more than **17⅓** left after the second purchase. It actually had **1.04** left. The gap identifies overconfidence about future self-control in this example. [Forecast bounds](https://kbitterpill.github.io/self-governance/#forecasts)
- [**The Cheapest Prize for a Sophisticated Present-Biased Agent**](papers/prize.pdf). Testing a fixed reward takes one backward pass. Deciding whether any reward within a given budget induces completion is **NP-complete**. [Prize calculator](https://kbitterpill.github.io/self-governance/#prize)

## Cooperation and game theory

- [**Equilibrium Payoffs and Memory in the Repeated Prisoner’s Dilemma**](papers/dilemma.pdf). We characterize the full subgame-perfect payoff set for the classic stage game at every discount factor, with public draws and private mixing. The minimum number of public instructions for the best equal payoff **diverges, then drops to six** at a critical discount factor. The payoff remains continuous. [Memory counts](https://kbitterpill.github.io/self-governance/#dilemma) · [Checks](evidence/dilemma/README.md)
- [**Computing Optimal Equilibrium Payoffs in Two-Player Repeated Games**](papers/games.pdf). With perfect monitoring and private randomization, no algorithm can uniformly approximate the best exact subgame-perfect payoff within **0.02**. The reduction fixes the discount factor and finite action sets, varying only two payoff entries. [Theorems 1–2](papers/games.pdf#page=2) · [Verifier](evidence/games/README.md)
- [**A Curved Boundary That Becomes a Line**](papers/curvature.pdf). In a repeated game with two actions per player and two public signals, the equilibrium payoff set has uncountably many exposed points. The distance to the limiting line is exponentially small in the effective horizon. [Stage game](https://kbitterpill.github.io/self-governance/#curvature)

## Market design and online decisions

- [**The Price of Equal Gains**](papers/gains.pdf). With normalized additive values, one truthful rule attains the sharp guarantee and gives both agents the same gain relative to an equal split. Allowing disposal cannot improve the uniform bound. [Studio allocation](https://kbitterpill.github.io/self-governance/#gains)
- [**A Uniform Horizon Bound for Multi-Choice Prophet Inequalities**](papers/selection.pdf). The strict comparison covers every capacity, extending [Fang’s two-choice result](https://hexagonmath.org/2612.00548v1). The bound holds uniformly as both the horizon and capacity grow. [Theorem 1](papers/selection.pdf#page=2)
- [**Changing the Cutoff in Random-Order Selection**](papers/order.pdf). The scheduled rule works for independent offers with different known distributions. It uses the same cutoff for all remaining capacities at a given time. [Compare policies](https://kbitterpill.github.io/self-governance/#order)
- [**How Much Is Another Price Worth?**](papers/prices.pdf) A third price raises the guaranteed share of optimal auction revenue from **73.11% to 82.37%**. [Price calculator](https://kbitterpill.github.io/self-governance/#prices)
- [**The Value of Information in Competitive Hiring**](papers/hiring.pdf). One constant governs the initial cutoff, the best applicant’s unemployment risk and equilibrium efficiency. With ten employers the risk falls from **8.46% to 6.43%**, the largest absolute reduction. [Compare market sizes](https://kbitterpill.github.io/self-governance/#hiring)
- [**Why the Fourth Place Is Different**](papers/fourth.pdf). With two or three places, the best advance order preserves the i.i.d. guarantee for sufficiently similar offer distributions. **From four places onward**, making a single offer stochastically better can put every fixed order below that benchmark. [Six-offer example](https://kbitterpill.github.io/self-governance/#fourth) · [Counterexample](papers/fourth.pdf#page=31)

## Mathematics

- [**Counting Self-Avoiding Walks in Four Dimensions**](papers/count.pdf). For nearest-neighbor walks on the four-dimensional integer lattice, even a single bounded subsequence of normalized counts would force a finite critical bubble. The second paper proves that the bubble is infinite. This establishes the divergence predicted in [Bauerschmidt et al., (1.23)](https://arxiv.org/pdf/1206.2092#page=5). The precise rate, conjectured to be proportional to $(\log n)^{1/4}$, remains open. [Counts by length](https://kbitterpill.github.io/self-governance/#count) · [Proof guide](evidence/count/README.md)
- [**The Bubble Condition for Self-Avoiding Walks**](papers/bubble.pdf). The critical bubble diverges in **every dimension up to four** for symmetric finite-range walks with strict self-avoidance or a fixed penalty for repeated visits. When the bubble is finite, the rescaled walk converges to Brownian motion. [Corollary 1](papers/bubble.pdf#page=2) · [Why four is critical](https://kbitterpill.github.io/self-governance/#bubble)
- [**Sign Alternation for Self-Avoiding Walk in High Dimensions**](papers/walks.pdf). The proof gives separate leading terms for even and odd lengths and identifies the singularity at the negative critical point. [First twelve terms](https://kbitterpill.github.io/self-governance/#walks)
- [**The Size and Structure of Minimum 1-Perfect Bitrades in Hamming Graphs**](papers/bitrades.pdf). For length 11 over five letters, the minimum is **28,800 words** across both lists. We also classify all minimizers up to equivalence. [Example](https://kbitterpill.github.io/self-governance/#bitrades)
- [**Counting Vertices of Polystochastic Polytopes**](papers/vertices.pdf). Among vertices of least common denominator exactly *q*, the leading coefficient is **min(q, d)**. Thirds already attain the full logarithmic growth rate in three dimensions. [Compare denominators](https://kbitterpill.github.io/self-governance/#vertices)
- [**Markov and Graver Complexity of Complete Bipartite Graphs**](papers/layers.pdf). As both dimensions grow, the logarithms of both complexities are asymptotic to **½ rm log min(r,m)**. A set of just two compatible tables can attain the lower bound. [Switch the layers](https://kbitterpill.github.io/self-governance/#layers)
- [**Three Colors Suffice for Universality of Transportation Polytopes**](papers/colors.pdf). Integer feasibility remains NP-complete even when a supplied fractional solution is positive on every available cell. [Constructed tables](https://kbitterpill.github.io/self-governance/#colors)

## Published questions answered

| Behavioral economics and game theory | Result |
|---|---|
| [A single wealth threshold for saving](https://debrajray.com/wp-content/uploads/2017/12/BernheimRayYeltekin2.pdf#page=19) · Bernheim, Ray & Yeltekin, §5.4, footnote 32 | The continuous model admits **arbitrarily many** separate saving ranges. One explicit economy has at least ten. [Paper](papers/ranges.pdf) · [Exact bounds](evidence/ranges/README.md) |
| [Minimum completion reward](https://arxiv.org/pdf/1603.08177#page=15) · Kleinberg, Oren & Raghavan, §3.3 | Finding the minimum is **NP-hard**, even with two choices per step. For any fixed rational present-bias factor *b* > 1, the optimal polynomial-time approximation factor is **b** unless P = NP. [Paper](papers/prize.pdf) · [Checks](evidence/prize/README.md) |
| [Identifying mistaken saving forecasts](https://sites.duke.edu/toddsarver/files/2021/07/Ahn-Iijima-Sarver-naive-self-control.pdf#page=46) · Ahn, Iijima & Sarver, Appendix B | **Two purchases and an account balance** can identify overestimation of self-control. This resolves the identification question beyond isoelastic utility. [Paper](papers/forecasts.pdf) · [Lean proofs](evidence/forecasts/formal/README.md) |
| [Equilibrium geometry](https://cowles.yale.edu/sites/default/files/2022-08/d1848.pdf#page=17) · Hörner, Takahashi & Vieille, third closing question | The perfect public equilibrium payoff set in their example is **nonpolygonal at every sufficiently high fixed discount factor**. A strictly concave arc converges to a straight segment. [Paper](papers/curvature.pdf) · [Incentive checks](evidence/curvature/README.md) |

| Market design and online decisions | Result |
|---|---|
| [Multi-choice prophet inequalities](https://arxiv.org/pdf/2205.00588#page=6) · Jiang, Ma & Zhang, §1.2 | For **every capacity**, the worst-case guarantee is approached only in the infinite-horizon limit. For *k* choices among *n* ≥ *k* i.i.d. offers, the worst-case ratio to hindsight exceeds its limit by at least **0.004√k / n**. [Paper](papers/selection.pdf) · [Lean proof](evidence/selection/README.md) |
| [Truthful fair division](https://www-cs.stanford.edu/people/hongyang/strategy_proof_allocation.pdf#page=3) · Han et al., Question 2 | For two agents with normalized additive valuations, the sharp welfare guarantee across item counts is **2(√2 − 1) ≈ 82.84%**. This improves on [Cheung’s 67.776% partial-allocation guarantee](https://arxiv.org/pdf/1604.05243#page=11) by **15.07 percentage points** while allocating every good. [Paper](papers/gains.pdf) · [Lean proof of the construction](evidence/gains/lean/Honest.lean) |
| [Competitive hiring](https://personal.ntu.edu.sg/xhbei/papers/secretary_aaai22.pdf#page=7) · Bei & Zhang, §5 | The fixed-cutoff equilibrium is unique and symmetric for any number of employers. Announcing unsuccessful hires reduces the asymptotic risk that the best applicant goes unhired by **68.7%**. [Paper](papers/hiring.pdf) · [Numerical certificate](evidence/hiring/README.md) |
| [Coarse price discrimination](https://arxiv.org/pdf/2611.29933#page=23) · Jin & Li, §7 | We derive the exact revenue guarantee for every fixed price count in the large-market limit. With three prices the sharp guarantee is **82.3657%**, up from a lower bound of 80%. [Paper](papers/prices.pdf) · [Lean proof of the optimization](evidence/prices/formal/README.md) |
| [Random-order selection](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/build/problems_source.json#L7928-L8029) · Ma, as cited by ORdős | One scheduled cutoff reduction improves on the optimal fixed threshold for every capacity above one. For two places the guarantee rises from [72.93%](https://arxiv.org/pdf/2108.12893#page=5) to **at least 75%** of hindsight. [Paper](papers/order.pdf) · [Checks](evidence/order/README.md) |

| Mathematics | Result |
|---|---|
| [Counting polystochastic vertices](https://arxiv.org/pdf/2406.14160#page=4) · Potapov & Taranenko, Conjecture 1 | For each fixed dimension *d* ≥ 3, **log V(n,d) ∼ d n<sup>d−1</sup> log n**. This attains the [three-dimensional upper bound](https://arxiv.org/pdf/2604.09290#page=17), closing the gap between 2 and 3 in the leading coefficient. [Paper](papers/vertices.pdf) · [Rank checks](evidence/vertices/README.md) |
| [Minimum 1-perfect bitrades](https://arxiv.org/pdf/2102.11142#page=17) · Sotnikova & Valyuzhenich, Problem 4 (5.6 in print) | The known construction is optimal at every admissible length. For alphabet size *q* and length *qr* + 1 the minimum is **2(q!)<sup>r</sup>**. The new cases are *q* ≥ 5 and *r* ≥ 2. [Paper](papers/bitrades.pdf) · [Lean proof](evidence/bitrades/README.md) |
| [Sign alternation for self-avoiding walks](https://personal.math.ubc.ca/~slade/clisby_slade.pdf#page=19) · Clisby & Slade, §6.1 | The lace coefficients alternate strictly in sign **at every length from two onward** in all sufficiently high dimensions. The dimension bound is uniform in length. [Paper](papers/walks.pdf) · [Enumeration](evidence/walks/README.md) |
| [Graver complexity](https://arxiv.org/pdf/1809.09932#page=1) · Conjecture recorded by Kosta & Thoma | The conjectured formula fails for **every m ≥ 4,096**. We prove that the Graver complexity of K<sub>3,m</sub> is strictly below 3<sup>m−1</sup> throughout this range. [Paper](papers/layers.pdf#page=2) · [Checks](evidence/layers/README.md) |
| [Universality of transportation polytopes](https://optimization-online.org/wp-content/uploads/2026/10/local_threshold_preprint.pdf#page=22) · Yu, §7 | Every nonempty rational polytope is affinely isomorphic to an **entire** three-way transportation polytope with binary line sums, at most three available cells per line and one axis of length three. [Paper](papers/colors.pdf) · [Construction](evidence/colors/README.md) |

## Reproduce the results

[PDFs](papers/) · [Proofs and calculations by paper](EVIDENCE.md)

The [build commands](EVIDENCE.md#reproduction) list the LaTeX file for each paper. Sources and checks are under [evidence](evidence/), with the selection manuscript in [manuscripts/selection](manuscripts/selection/).

[Download the archive](https://github.com/kbitterpill/self-governance/releases/download/v1.3.0/self-governance-twenty-four-preprints.zip) and run the following command from the extracted folder with Python 3.11 or later.

~~~sh
python3 -B tools/check.py
~~~

[@kbitterpill](https://x.com/kbitterpill) directed the research. GPT‑6.3 Astra led the development of the models, proofs and computational checks, with additional contributions from Claude and Gemini. [Contributions by paper](EVIDENCE.md#research-process-and-attribution)
