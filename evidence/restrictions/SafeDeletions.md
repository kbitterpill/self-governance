# When can buying a restriction hurt?

**A criterion for safe voluntary commitment**

Suppose someone benefits whenever they pay to block one option. Paying to fix the entire decision in advance also works for them. Should an assistant offer to block two options as a package? The person may willingly pay for both and be worse off. Four options suffice. Each is sometimes chosen.

At a fixed informed state, call a forecast **safe for every paid deletion the person accepts** if the buyer never pays more than the expected value of the resulting change. With a common value of money this holds exactly when the forecast keeps the same fraction of every departure from the informed ranking and puts the remaining probability on following that ranking. Four options suffice to exhibit any failure, in any positive dimension. Without a common price direction five can be necessary.

The claim is about the size of a possible counterexample. It places no constant bound on the number of observations needed to find one. When available options can be mixed and repriced within the specified bounds, prices and savings from complete commitments locate the largest confident mistake within a sharp factor of two. A separate comparison uses two advance answers and two live rates to predict purchase of a new bundle for eight points and an average net loss of at least eight. It allows one point of regret at purchase and conditional lapses at the live decision.

**Where this starts.** The possibility of harm from partial commitment is known. [Ahn, Iijima, Le Yaouanq and Sarver, early working paper, §6, Theorems 6–7](https://cowles.yale.edu/sites/default/files/2022-09/d2074.pdf#page=30) establish a deterministic harmful-subset result and distinguish complete commitments. The contribution proposed here is an exact characterization for arbitrary probability laws over expected-utility rankings, with small witnesses and a quantitative test. Section 4 separately proves the implication left open in [footnote 36 of the published article](https://eml.berkeley.edu/~dahn/AILS_naivete.pdf#page=30).

## 1. When two blocks backfire

The standard throughout is the person's informed evaluation of what finally happens, less any fee. The person knows what they want protected. The choice they will make when the moment arrives is uncertain. A restriction is an offer to replace a finite menu $M$ with a nonempty subset $N$. Each offer is evaluated against keeping $M$ for free. Its fee is paid up front, never changes later incentives and carries no new information. There is no extra cost of resisting temptation or intrinsic value from particular procedures. Later sections explain why these assumptions matter.

A **safe** sale gives a nonnegative expected benefit to a willing buyer, conditional on what they know when they buy. This permits a loss on some realizations. It makes no claim about the seller's revenue or the authority to impose a restriction. The offer is optional and the fee is strictly positive. We use strict purchase, with the same safety criterion if purchases at positive indifference prices are included.

### Four options

Let an option have a load $a$ on an uncertain future priority $w$ and an informed cost $c$. The person values it at $-c$ now. Later they maximize $aw-c$. Both the forecast and the actual choice resolve ties in favor of lower cost. Loads and costs are known. The two activities to be blocked respond to opposite changes in the same priority. Only differences in load matter. A common shift can make them all positive.

| Option | Load | Cost | After buying both blocks |
|---|---:|---:|---|
| Keep the plan | 0 | 0 | Available |
| A difficult substitute | −60 | 20 | Available |
| A mild diversion | −50 | 2 | Blocked |
| An expensive diversion | 30 | 10 | Blocked |

| Live priority $w$ | −3 | −1 | 0 | 1 |
|---|---:|---:|---:|---:|
| Actual probability | .10 | .40 | .10 | .40 |
| Forecast probability | .025 | .10 | .475 | .40 |
| Cost if free | 20 | 2 | 0 | 10 |
| Cost after both blocks | 20 | 20 | 0 | 0 |
| Gross saving | 0 | −18 | 0 | 10 |

At $w=-1$ the person switches from the mild diversion to the worse substitute. At $w=1$ the block saves ten. All four unrestrained outcomes are strict choices in some state. The benefit at the positive priority contributes $.40(10)=4$. Substitution costs $.10(18)=1.8$ under the forecast and $.40(18)=7.2$ in fact. Thus the forecast gross saving is $2.2$ and the actual gross saving is $-3.2$. **At a fee of one they expect a gain of 1.2 and lose 4.2 on average.**

The package is offered against staying free. The person need not want to buy each block separately or choose the package over two equally priced alternatives.

This person is optimistic in a strong sense. They keep all the positive-priority probability, keep only a quarter of the negative-priority probability and put the missing mass on choosing with their informed ranking. Any complete commitment they will pay for is safe. Even more, **every paid single deletion they would accept, from any menu on this line, is safe**. Removing an option of minimum cost cannot improve on a state in which it wins. For any other removed option, beating a fixed minimum-cost option requires $w$ to be on just one side of zero. Elsewhere the removal has no effect. On that side the forecast is a constant fraction of the actual law, so a positive forecast gain cannot be too high. This proof covers arbitrary finite menus, including ties, since the informed value of any live tie is fixed.

### The criterion with a common money unit

Allow $d$ attributes and a common linear transfer. Subtract the informed attribute coefficients from the live ones, offsetting the difference in the price. Then $w\in\mathbb R^d$ is the **change** in marginal values, the live score is $a\cdot w-c$ and the informed value is $-c$. Write $\mu$ for the actual law of $w$, $\nu$ for the person's forecast and $\delta_0$ for always acting according to the informed evaluation. No density or moment assumption is needed. Assume the institution can vary the attributes and transfers over a neighborhood, so any finite construction can be implemented after a common translation and positive rescaling.

For a restriction write $G(w)$ for the difference between the informed values of the actions chosen on $N$ and $M$. Put $F=E_\nu G$ and $A=E_\mu G$. All its sales at positive prices are safe exactly when

$$
 F>0\quad\Longrightarrow\quad A\ge F. \tag{S}
$$

If this fails, any fee between $\max(0,A)$ and $F$ gives a harmful voluntary purchase.

**Theorem 1.** The following are equivalent at a fixed informed state.

* Every sale of a restriction is safe.
* Every such sale from at most four options is safe.
* For some $0\le q\le1$,
$$
 \nu=q\mu+(1-q)\delta_0.
$$

Four is the smallest universal bound. A single restriction, including deletion of two options, is sold against the original menu. If the forecast has no atom at zero, the condition forces entirely accurate forecasts. Thus even a small error in a continuous forecast admits some harmful purchase, with no uniform lower bound on the harm. The theorem also ensures that a willing buyer selecting from several such restrictions does at least as well as keeping the original menu. Adding one product to an existing range can displace a different purchase, which is a separate comparison.

**Proof.** At $w=0$ reducing choice cannot improve informed utility. The displayed law therefore gives $F\le q A$, proving sufficiency. At $q=0$ no positive price is attractive.

For necessity let $H_a=\{w:a\cdot w>1\}$. Against the baseline $(0,0)$ a single temptation $(a,1)$ causes a loss of one exactly on $H_a$. Selling its removal implies $\nu(H_a)\le\mu(H_a)$.

Now take nonzero collinear $a,b$, and arbitrary $s,t>0$. Let the retained set contain $(0,0)$ and $(tb,t)$. To form the original menu add two more options

$$
 (2tb,0),\qquad (sa+2tb\,1_{\{\text{same direction}\}},s).
$$

In the retained set the loss is $t1_{H_b}$. In the original set the first added option protects against the retained temptation wherever it could win. The second causes a loss $s$ exactly on $H_a$. For rays pointing the same way it competes against the first added option. For opposite rays it competes against zero. In each case a tie goes to the option without an informed loss. The gain from buying the restriction is therefore

$$
 s1_{H_a}-t1_{H_b}. \tag{P}
$$

Set the coefficients to equalize the two expected losses under the actual law. Applying (S) and then reversing the trade forces the two forecast losses to coincide too. Zero actual tails already have zero forecast probability. Thus the ratio of forecast to actual probability is common to all nonzero tails of each scalar projection, on both sides of zero.

For almost every direction under a uniform draw, the hyperplane through zero has no mass under either law except possibly at zero, by Fubini. For such directions the ratio is the same number $q=\nu(w\ne0)/\mu(w\ne0)$, at most one. If the denominator vanishes the binary tests already imply $\nu=\delta_0$. Otherwise the scalar projections agree with the claimed mixture on a dense set of directions and hence everywhere by continuity of characteristic functions. Projection uniqueness gives the stated law.

The construction allows an option that matters only after other options are removed. The example above requires four options and the displayed witness uses all four with positive probability. In any three-option menu a proper restriction either removes one option or commits completely. All those purchases are safe for the example. In any higher dimension put the same two laws on a line through zero. Every offered menu then reduces on their support to a one-dimensional problem, so the lower bound holds in every positive dimension. $\square$

**An explicit price.** For unequal ratios orient the two directions so $\mu(H_b)\nu(H_a)>\mu(H_a)\nu(H_b)$. Choose $s=\mu(H_b),t=\mu(H_a)$. The actual benefit in (P) is zero. The buyer who pays half the positive difference of products expects to gain exactly what they lose, in the same units. If the entire construction must be rescaled, rescale the fee too.

**Are unused options necessary?** With at least two attributes and full support of actual live tastes, a strict witness can make every option win with positive probability. In (P) the four points are at distinct positions $r_i$ on a line. In a transverse dimension give point $i$ an additional coordinate $\eta^2 r_i^2$. Every point is then an exposed vertex and wins on an open set of live tastes, hence with positive probability under full support. Multiply the original slopes by $1-\eta$ while keeping costs fixed. For each fixed live vector the original strict inequalities persist for small $\eta$ and at former ties the lower-cost item wins to first order, up to ties of equal cost. Bounded convergence preserves any strict loss and strict purchase. This argument permits small changes of the physical alternatives. In the displayed one-dimensional example all four are already used.

**Economic implication.** Optimism about complete commitment permits many beliefs about *which* temptations are likely. Safety under partial commitment rules most of them out. A restriction can protect on one occasion and make substitution worse on another. The price a person puts on that trade depends on the relative accuracy of their forecasts across the two occasions.

## 2. A prediction at ordinary choice margins

Theorem 1 ranges over all schedules and fees. For an applied test the question is harder. Can a few different offers predict both an untried purchase and a material loss? Here are sufficient conditions. The priority distributions may be continuous, discrete, heterogeneous across people and very badly forecast.

### The offered bundle

Use the same score, $aw-c$, with informed cost $c$. In this example both costly activities cost 100 points. The goal of the four preliminary comparisons is to evaluate the **new** purchase, whose response is withheld.

| Option | Load $a$ | Cost $c$ | After buying |
|---|---:|---:|---|
| Keep the plan | 0 | 0 | Available |
| Substitute | −300 | 100 | Available |
| Short break | −250 | 0 | Blocked |
| Diversion | 150 | 100 | Blocked |

The fee for the two blocks together is eight. Each preliminary binary menu offers the original plan at zero and one other option. A complete commitment removes the other option. A live choice can be anything within one point of the highest live score. The total probability of a choice worse than that is at most 5% conditional on the priority, the person, the menu and the relevant selection history. The same bound applies in the person's forecast. No equality or independence of mistakes across menus is required. Allow one point of regret on each purchase decision.

### Four preliminary observations

First identify people who give both of these answers.

* They **pay 38** to remove $(150,105)$ from its binary menu.
* They **decline at eight** to remove $(-300,95)$ from its binary menu.

Measure the following two live rates within that same group.

* At least 60% choose the costly option in the binary menu with $(-300,105)$.
* At most 25% choose the costly option when a fair draw gives either $(150,95)$ or $(-50,95)$ against the plan. The draw is revealed before the live decision.

The second rate pools two known offers. There are two advance answers and three distinct live menus. The live menus can be assigned to different occasions or people by randomization within the group. One needs the same underlying laws, known assignment chances, consistent terms and choices that do not affect later opportunities. The two advance answers have to be linked to identify the group. No one has to reveal $w$ or make all live choices at once.

**Theorem 2.** Under these conditions everyone in the group buys the eight-point bundle. The forecast gross benefit is at least 15.76 points for each buyer. The actual mean gross benefit is nonpositive. The group therefore loses **at least eight points per buyer** on average.

### Proof

Write $P(a,c)$ for the live probability of selecting the costly option against the plan, and $\widehat P$ for its forecast. Use individual probabilities for a person's prediction and group averages for actual effects. The first two decisions, including one point of error, imply

$$
 \widehat P(150,105)\ge37/105,\qquad
 \widehat P(-300,95)\le9/95.
$$

The best costly score less the best zero-cost score in the unrestricted menu is

$$
 \max\{150w,-50w\}-100.
$$

For $w<0$ the substitute must beat the short break, giving the difference $-50w-100$. For $w\ge0$ the diversion must beat the plan. In the restricted menu the corresponding difference is $-300w-100$.

Let $p_M,p_N$ denote the costly choice probabilities on the two new menus. At a given priority, if the harder binary comparison can produce a costly choice within tolerance, the corresponding easier contest favors a costly choice by more than one. Otherwise the harder choice occurs only through a lapse. This costs **one** allowance of .05 per comparison. Specifically,

$$
 \begin{aligned}
 \widehat p_M &\ge \widehat P(150,105)-.05,&
 \widehat p_N &\le \widehat P(-300,95)+.05,\\
 p_M &\le P(150,95)+P(-50,95)+.05,&
 p_N &\ge P(-300,105)-.05 .
 \end{aligned} \tag{1}
$$

For the pooled upper bound, if either load gives a score of at least 99 before paying 100, one of the 95-point binary offers has costly-choice probability at least .95. Otherwise the unrestricted costly choice has probability at most .05. This is why the allowance need only be added once even in the pooled comparison. The same proof works with any separation strictly larger than twice the one-point tolerance.

The gross saving equals the change in probability times 100. The lower bound in the forecast and the upper bound in fact are therefore

$$
 100(37/105-9/95-.10)>15.76,\qquad
 100(2\cdot .25-.60+.10)=0 .
$$

The forecast advantage after the fee is greater than the purchase tolerance. The actual effect is a group average. No individual loss is inferred merely from two group rates. $\square$

**Feasibility.** Give the priorities $-3,-1,.1,1$ actual probabilities $.03,.58,.01,.38$. The forecast keeps the positive probabilities and a tenth of each negative probability, moving the remainder to zero. With exact choices the first two commitments are worth 39.9 and 5.795, and the two live rates are .61 and .205. The bundle has forecast gross benefit 32.2 and actual gross benefit $-20$. Its buyers lose 28 after the fee. All four original options are chosen with positive probability. The single-deletion and complete-commitment argument of §1 still applies to this example. Small changes in the nonzero priorities preserve the strict live comparisons on the measured menus.

**What would weaken the conclusion?** A marginal lapse bound pooled over priorities does not justify the single allowance in (1). A person who expects the very act of buying to alter the distribution of the live priority, or who values the procedure itself, also falls outside this comparison. The rates in the theorem are population probabilities. With sample estimates one can insert valid lower and upper confidence limits into (1), respecting the selection rule.

## 3. How large a mistake can bounded offers expose?

A qualitative failure at tiny stakes might be unimportant. This section measures the largest loss a designer can elicit while leaving the buyer a clear reason to accept. It uses the exact choice model of §1 and expresses everything in the buyer's own units.

Take a convex feasible set $K$ of loads and informed costs between zero and $B$. Every pair in this product is feasible. Feasibility is a modeling condition here. If available alternatives cannot be mixed or repriced, the numerical construction need not be available. For every nonempty finite menu $i$ normalize its lowest cost to zero by subtracting it from all costs. This leaves all live choices unchanged. Let

$$
 F_i=E_\nu c_i(w),\qquad A_i=E_\mu c_i(w)
$$

be the forecast and actual savings from complete commitment to an informed best item. The first can be measured by the highest price the person will pay to lock in a best item. The second is the mean informed cost actually incurred on that menu. The comparison is within one informed state or one population with the same valuation and forecasts. It need not hold when a different group selects each price.

**A measure of material harm.** Let $H$ be the supremum, over nested menus $N\subseteq M$ in the feasible product and positive fees $p$, of

$$
 [\min\{F-p,\ p-A\}]_+ . \tag{2}
$$

Here $F,A$ are the forecast and actual gross gains of the proposed deletion. A value greater than $m>0$ means the buyer expects to gain more than $m$ after paying and actually loses more than $m$ in expectation. A buyer who tolerates regret $m$ still accepts. Prices can approach zero. Supremum is intentional.

**A number computed from complete commitments.** Fit the best common fraction to the forecast savings across menus,

$$
 D=\min_{0\le q\le1}\sup_i\frac{|F_i-q A_i|}{1+q}.
$$

The denominator treats a one-point error on either side of the comparison symmetrically. The fit has an exact two-record formula. Omit pairs with zero denominator.

$$
 D=\max\left\{\sup_i\frac{(F_i-A_i)_+}{2},\
 \sup_{i,j}\frac{|F_i A_j-F_j A_i|}{F_i+A_i+F_j+A_j}\right\}. \tag{3}
$$

**Theorem 3.** With bounded costs and the same feasible loads throughout,

$$
 \boxed{D\le H\le 2D.} \tag{4}
$$

Both constants are sharp. With only part of the catalog, its own $D$ still gives a valid lower bound. A violation from two observed binary menus can be converted into an offer from at most five options. Four suffice for the qualitative criterion of §1 where a common rescaling may be needed.

### Why two records suffice for the lower bound

Put $t=q/(1+q)$ in $[0,1/2]$. Each constraint $|F_i-t(F_i+A_i)|\le m$ gives a closed interval for $t$. All intersect if and only if each is feasible in $[0,1/2]$ and every lower endpoint is at most every upper endpoint. This elementary interval fact also holds for infinitely many closed intervals in a compact interval. An infeasible single interval gives the first term of (3). Comparing endpoints gives the second. This proves the formula.

For one menu choose the fee halfway between its two values. For two menus orient the difference in (3) positively, let $S_i=F_i+A_i$ and put $\alpha=S_j/(S_i+S_j)$. We will construct a restriction with state gain

$$
 \alpha c_i(w)-(1-\alpha)c_j(w). \tag{5}
$$

Its forecast is precisely the positive ratio in (3). Its actual value is the negative of that ratio. A sufficiently small positive fee gives any strictly smaller common margin.

Here is the offer. Replace every item of $j$ by its original load at cost zero, denoting this new set by $j^0$. If $a_*$ is a best item of $i$, retain the menu $N$ of all mixtures $\alpha a_*+(1-\alpha)b$ for $b\in j$. The original menu also includes **every mixture of one item of $i$ and one item of $j^0$** at the same weights. Mixtures average loads and costs. Convexity of the feasible set and the common cost bound keep all items feasible.

In this product of lists, maximizing the live score separates into the two component choices. The informed cost is $\alpha c_i(w)$ since the second component is free. Every retained item is matched by an item of the product with the same load and weakly lower cost. If its cost was positive this improvement is strict. The retained menu alone incurs $(1-\alpha)c_j(w)$. This gives (5), including ties. Two binary menus give at most four product items and two retained items, with at least one overlap.

**A calculation from §1.** Compare the plan with the expensive diversion alone. Removing it is forecast to save four, and actually saves four. Compare the plan separately with the substitute. Removing it is forecast to save 2.5 and actually saves ten. Each complete commitment is safe. Yet the two pairs of numbers imply a discrepancy of $60/41$ from (3). Put weight $25/41$ on the first menu in the construction. The new restriction is valued at $60/41$ before paying the fee and actually costs the buyer $60/41$ even before the fee. At a quarter-point price the buyer expects to gain about 1.21 and loses about 1.71.

### Why no other restriction gains more than a factor of two

Let $\Delta_0\ge0$ be the increase in the lowest available cost after the deletion. The costs $c_M,c_N$ below are normalized separately. For $r_i(q)=F_i-qA_i$,

$$
 F-q A=r_M(q)-r_N(q)-(1-q)\Delta_0 .
$$

If both margins in (2) reach $m>0$, then $F-qA\ge(1+q)m+(1-q)p$. Hence $(1+q)m\le2\sup_i|r_i(q)|$. Minimize over $q$ to obtain (4). Even a very complicated restriction cannot create a large confident mistake if a common fraction fits all the full-commitment prices closely.

**Sharpness.** Let $B=1$ and $K=[-1,1]$. First let actual $w$ be zero and forecast $w$ be three. A binary menu giving a sure loss of one only at three has $D=1/2$. No sale has $F-A>1$ because $G(0)=-\Delta_0$ and $G(3)\le1-\Delta_0$. Thus $H=D$. Next let $w$ take values $3,-3$ with equal actual probabilities and forecast probabilities $.5+\delta,.5-\delta$, $0<\delta<.5$. At $q=1$ every full-commitment discrepancy is at most $\delta$ before division. Opposite unit losses give $D=\delta/2$ by (3). Retain $(0,0),(-.5,1)$ and add $(-1,0),(.5,1)$ to the original menu. The gains at $3,-3$ are $1,-1$, giving $F=2\delta,A=0$. At price $\delta$ both margins are $\delta$. Thus $H=2D$.

**Precision.** If measured $F_i,A_i$ are each within $\eta$ of their true values throughout a measured catalog, its fitted $D$ changes by at most $\eta$. With the mixture selected from the measured pair, each of the two achieved gains before the fee is within $\eta$ of its prediction since the absolute weights sum to one. This is an error bound on the two input values. If the user may also make mistakes inside the constructed menu, the product identity can fail. The separate price buffers in §2 address that problem for a specific sale.

### Finding a sale that survives uncertainty in the records

For a finite catalog let $F_i$ and $A_i$ each lie in a reported interval, with superscripts $-$ and $+$ for the endpoints. An investigator can choose the new offer before finding out the exact inputs. The best guaranteed common margin within the two-record construction, in the supremum sense, is

$$
 \begin{aligned}
 D_{\rm box}=\max\bigg\{0,\ \max_i \frac{F_i^- - A_i^+}{2},\quad
 \max_{i,j} \frac{F_i^- A_j^- - F_j^+ A_i^+}
 {F_i^- + A_i^+ + F_j^+ + A_j^-}\bigg\}.
 \end{aligned}
$$

Use nonnegative intervals and omit zero denominators. The last maximum uses ordered pairs. For a winning pair put weight $(F_j^+ + A_j^-)$ divided by that denominator on $i$ in (5). Any positive price strictly below $D_{\rm box}$ leaves a positive margin on both sides. For a winning single menu use the midpoint of $F_i^-$ and $A_i^+$.

**Proof.** At fixed $t$ the range of $F_i-t(F_i+A_i)$ is an interval. Its lower end uses $F_i^-,A_i^+$ and its upper end uses $F_i^+,A_i^-$. Requiring intersection with $[-m,m]$ gives exactly the preceding endpoint proof, now with these two different pairs. Hence $D_{\rm box}$ is the minimum $D$ over the rectangular set of records. The two-record offer at the stated weight has forecast gain at least $D_{\rm box}$ and actual gain at most $-D_{\rm box}$. No mixture of signed loss records with absolute weights summing to at most one can guarantee more. At a minimizing record, for a fitted $q$, the absolute value of its forecast gain less $q$ times its actual gain is at most $(1+q)D_{\rm box}$. Apply the margin inequality in the proof of (4). The upper statement treats the rectangle as the uncertainty set. If some combinations are impossible under the economic model the guarantee remains valid and may improve.

For the two prices from §1, allowing a quarter point of error in each of the four inputs gives $D_{\rm box}=199/164$. A fee of .20 still leaves a forecast gain above one point and an actual loss above one point. [The calculation tool](sale_certificate.py) reports the supporting pair, offer weights and trade under either point values or intervals.

### Exact bounds when the set of allowable offers matters

There is an exact dual interpretation of the bounds. With $r_i$ as above let

$$
 L=\min_{0\le q\le1}\frac{\sup_i r_i(q)-\inf_j r_j(q)}{1+q}.
$$

Then $H\le L\le 2D$. If loads are unrestricted while costs remain in $[0,B]$, **$H=L$**. More generally, for any convex load set, $H$ equals the corresponding minimum when the numerator is the supremum over *allowed nested pairs* of $F-qA$. The latter formula also applies to a finite catalog containing the option of no change when the person must buy before an independently randomized rule is revealed, with one common fee paid up front. Selecting a sale after the draw gives a different problem.

To prove this, the closure of the attainable pairs $(F,A)$ is compact and convex. Combine two deletion experiments using all pairwise mixtures of their original items and all pairwise mixtures of their retained items. Linear scores and the tie rule make the gains mix exactly. For a fixed pair the best common margin, prior to taking the positive part, is $\min\{F,(F-A)/2\}$, by optimizing the fee over $p\ge0$. This is the minimum of $(1-t)F-tA$ over $0\le t\le1/2$. The zero change is feasible, so the overall optimum is nonnegative. For the finite-catalog version the common fee buys the lottery over restrictions and the same lottery over original menus is available free. Convexity then follows from linear evaluation before the draw. The finite-dimensional minimax theorem interchanges the maximum over the compact convex set with this minimum. Substitute $q=t/(1-t)$.

With unrestricted loads one can add, instead of averaging, the two components in the construction of (5). The product cost is still just the cost from $i$, and the retained cost just that from $j$. This attains every difference $r_i(q)-r_j(q)$, proving the claim. When loads are bounded the sum may be infeasible, so the same equality would need justification.

**A strict example with bounded loads.** Let $K=[-1,1],B=1$, $w=\pm1/4$, with positive probability $1/2$ in fact and $3/4$ in the forecast. Then $D=1/16$, $L=1/8$, while $H=1/11$. A normalized cost at either state is at most $1/2$, and opposite binary menus approach losses of $1/2$ at just one state. This gives $D$ by (3) or the bound at $q=1$. For $L$, the two binary menus give a difference of residuals tending to $1/4$ independently of $q$, and $L\le2D$.

Write the two gains as $a,-b$. The margin is at most $\min\{(3a-b)/4,(a+b)/8\}\le a/3$. Let $k_M^+,k_N^+$ be the loads selected at the positive state. Live optimality implies $a\le(k_M^+-k_N^+)/4$. The change from positive to negative in selected cost in $N$ is at most $(k_N^++1)/4\le1/2-a$. The opposite cost change in $M$ is at most $1/2$. Thus $a+b\le1-a$, so the margin is at most $\min\{a/3,(1-a)/8\}\le1/11$. For small $\epsilon>0$ take

$$
 \begin{aligned}
 N&=\{(-1/11,5/22-\epsilon),(-1,5/11-2\epsilon)\},\\
 M&=N\cup\{(1,1/2-2\epsilon),(-1,0)\}.
 \end{aligned}
$$

The live choices are strict. They give $a=3/11-\epsilon$, $b=5/11-2\epsilon$. Letting $\epsilon$ and the fee decrease to zero gives the claimed supremum.

## 4. What complete commitment reveals

This section moves beyond a common value of money. It supplies the order criterion for complete commitment and the setting for the five-option result. It also answers the implication identified as open in [Ahn et al., Appendix A, footnote 36](https://eml.berkeley.edu/~dahn/AILS_naivete.pdf#page=30). The published article treats the missing implication as technical. [Dekel and Lipman, Lemma 5](https://sites.bu.edu/blipman/files/2021/10/randomselfindulgence2012.pdf#page=21) already use two informed utility levels, with options indexed by a continuum. Here **finite menus suffice even with unrestricted support** on a compact metric prize space. The size of the largest normalized violation has a probability interpretation.

### Lotteries and payment for control

Let $C$ be a compact metric space of consequences and $\Delta(C)$ the lotteries on $C$. Utility indices are continuous real functions on $C$, extended linearly to lotteries. At the informed date the person knows a nonconstant index $u$. They forecast a probability law of the live index, and later one index is realized. Both laws are countably additive Borel probabilities on the space of continuous functions with its uniform norm. They put no mass on constants. No finite list of utilities is assumed to span their supports.

For a compact nonempty menu $M$ write

$$
 f_{u,M}(v)=\max\{u(p):p\in M,\ v(p)=\max_{q\in M}v(q)\}.
$$

Given any law $\rho$ of the live index let $W_\rho^u(M)=\int f_{u,M}\,d\rho$. At fixed $u$ this is the informed value of the action selected under that law. The upper tie convention matters. Giving the person the right to choose before exposure to temptation yields $\max_M u$.

A singleton containing $p$ always has value $u(p)$, regardless of the law of temptation. Hence the ordinal comparison that whenever a singleton strictly beats $M$ under $\nu$ it also beats $M$ under $\mu$ is equivalent to the pointwise inequality $W_\nu^u(M)\ge W_\mu^u(M)$. One direction is immediate. If the inequality fails, both values lie between the worst and best informed values on $M$. A lottery mixing those two outcomes gives a singleton strictly between the values, contradicting the comparison. This is the link to comparative temptation aversion in Theorem A.1 of Ahn et al. If a fee is used, it is paid before the live stage on the informed utility scale. It need not have the same marginal value at the live decision.

Complete commitment to an informed best item is worth $\max_M u-W_\nu^u(M)$ to the buyer and saves $\max_M u-W_\mu^u(M)$ in fact. Thus every such purchase is safe if and only if the same pointwise inequality holds on every menu. Safety then extends to every commitment to any single member of the same menu.

### The order and the price gap

Fix $u$. Regard positive affine copies of a nonconstant index as the same ranking. Write $v'\succeq_u v$ if $v'$ is equivalent to a convex combination of $u$ and $v$, or if $v$ is equivalent to $-u$. This is the alignment order of Ahn et al. The ranking opposite to $u$ is at the bottom. A set is upper if it contains every more aligned ranking whenever it contains a ranking.

Let $\mu$ be the actual law and $\nu$ the forecast law. Say the forecast is optimistic in the weak sense if $W_\nu^u(M)\ge W_\mu^u(M)$ for all menus. This is a one-sided claim. A mixture of favorable and unfavorable mistakes need not satisfy either one-sided order.

**Theorem 4.** With the assumptions on $C,u,\mu,\nu$ above, the following three expressions give a common number.

$$
 \begin{aligned}
 D_u(\mu,\nu)
 &=\sup_M \frac{[W_\mu^u(M)-W_\nu^u(M)]_+}
                      {\max_M u-\min_M u}\\
 &=\sup_{B\ \mathrm{Borel\ upper}}\{\mu(B)-\nu(B)\}\\
 &=\min_{(V,\widehat V)}\Pr\{\widehat V\not\succeq_u V\}.
 \end{aligned} \tag{6}
$$

In the first line use compact menus with positive denominator. In the last line match the two given laws in any way. The last expression is a mathematical best matching. It is not the probability that a particular person's unobserved forecast and realization were paired that way.

The first supremum is unchanged if one uses only finite menus of finite lotteries with exactly two distinct $u$-values. It is also unchanged, separately, if one uses only all finite menus of rational lotteries on any fixed countable dense set of consequences with positive range, allowing more than two utility levels. Consequently weak optimism is equivalent to stochastic dominance of the forecast in the alignment order, with no restriction to finite-dimensional support. Interchanging the two laws gives the reverse gap.

### Proof

Normalize nonconstant live indices to have minimum zero and maximum one on $C$. This is a closed subspace of the separable complete metric space of continuous functions in the uniform norm, hence Polish. Normalization preserves the value of every live tie. Upper events in the original space are saturated under positive affine transformations, so this normalization also preserves the relevant probability comparisons.

**Upper bound.** For each compact $M$, $f_{u,M}$ is upper semicontinuous in $v$. Along any convergent sequence take a convergent subsequence of the maximizing lotteries in compact $M$. Its limit maximizes the limiting live score. Its informed value cannot exceed the best informed value at that score. The function is also increasing in alignment. Moving a live ranking toward $u$ cannot lower the informed utility of a maximizer, by adding the two maximizing inequalities with the positive coefficients. At the endpoints use the tie convention and the fact that $-u$ picks a worst option. Integrating the upper contours of the value rescaled to $[0,1]$ proves the first line of (6) is at most the second.

**Separation by a finite test.** If $y\not\succeq_u x$, there is a signed measure $z$ of finite support and total mass zero such that

$$
 u(z)=1,\qquad x(z)>0,\qquad y(z)<0. \tag{7}
$$

To see this, work modulo constant functions. The class of $y$ lies outside the closed cone generated by $u,x$, and $x$ is not opposite to $u$. These relations hold already on some finite set of consequences. Indeed a basis of the span of $1,u,x,y$ has an evaluation matrix of full column rank on a finite set, since otherwise all evaluations would fail to span its algebraic dual. Separate the class of $y$ from the cone there. The separating functional can be chosen strictly positive on both generators by a small perturbation toward a functional positive on both. Such a functional exists since the generators are nonzero and not opposite. The dual of the quotient consists of zero-total-mass signed vectors. Rescale to obtain (7). The same argument shows the order is closed, since each failure has an open strict witness.

**Turning many tests into one menu.** Let $B$ be an upper event with $\mu(B)>\nu(B)$. Choose nonempty compact sets $K\subset B$ and $D\subset B^c$ capturing all but arbitrarily little of $\mu(B)$ and $\nu(B^c)$ respectively. For every $x\in K,y\in D$, (7) applies. At fixed $x$ a finite subcover of $D$ gives finitely many linear tests whose minimum is positive at $x$ and strictly negative everywhere on $D$. Finitely many such positive neighborhoods cover $K$. Take the maximum of their minima. The resulting continuous score is positive on $K$ and negative on $D$.

Every such finite expression is the difference

$$
 \max_{z\in H}v(z)-\max_{z\in L}v(z)
$$

for two finite lists of zero-mass vectors with $u(H)=1$ and $u(L)=0$ element by element. A primitive test uses $\{z\},\{0\}$. For clarity, write sums of lists for all pairwise sums. To take the maximum of two scores use

$$
 H=(H_1+L_2)\cup(H_2+L_1),\qquad L=L_1+L_2 .
$$

To take their minimum use $H_1+H_2$ as the high list and the mixed union as the low list. Their informed levels are then two and one. Translate both lists by the negative of a common zero-mass vector with informed value one. This leaves their difference unchanged. The identities follow from ordinary addition of maxima.

Put a common strictly positive lottery on the union of the finite supports. Add a small common positive multiple of every vector from the two lists. All resulting vectors are probabilities. The resulting menu has exactly two informed levels, with the high group selected on $K$ and the low group on $D$. Its normalized gap is at least $\mu(K)+\nu(D)-1$. Inner regularity gives the reverse inequality in (6).

**A countable menu library.** The two strict separations have uniform margins on $K$ and $D$. Approximate every lottery by rational masses on the specified countable dense set. The approximation can be made uniform over the evaluations in $K\cup D\cup\{u\}$ by compactness in the uniform norm, using a finite net of functions. Thus the winning groups on the compacts persist and the informed values of the two groups can be brought arbitrarily close to their original levels. The normalized gap loses arbitrarily little. This step uses robust tests on the two compact sets. Merely approximating a menu containing ties need not preserve its price.

**Transport interpretation.** On the normalized space the order is a closed partial order. Antisymmetry and transitivity follow from the two-generator cone definition, with $-u$ as bottom and $u$ as top. For completeness, an intermediate ranking other than the bottom cannot generate the bottom together with $u$. Two distinct intermediate rankings cannot each lie between the other and $u$. The upper-set deficit equals the least mass of misordered pairs by [Kamihigashi and Stachurski, equations (2)–(4)](https://arxiv.org/pdf/2409.19876#page=2), using upper contours to pass between increasing functions of oscillation one and upper sets. A coupling on the normalized space lifts to the original laws by conditioning on the normalized indices. This proves the last equality. $\square$

**Consequence for private information.** The countable library is common across private states. If two candidate conditional laws agree on all those tests for a given informed evaluation, both directional gaps in (6) vanish, hence their menu values agree on the full domain. A positive normalized gap may require very small utility differences or very large menus. Theorem 4 gives no uniform finite-sample guarantee for recovering its supremum.

## 5. Why a fifth option can matter

Take the general lottery model of §4 with the informed $u$ fixed. A price is an additive debit at the time of purchase. We no longer assume any common direction of value in the later lottery space. All laws below are laws of **rankings**, so positive affine copies are identified. Write $+$ and $-$ for the rankings represented by $u$ and $-u$, respectively.

**Theorem 5.** Every paid restriction that the person strictly prefers to remaining free is safe if and only if, for some $0\le q\le1$ and $0\le e\le q\mu(\{-\})$,

$$
 \nu=q\mu+(1-q+e)\delta_+ -e\delta_- . \tag{8}
$$

Five options suffice, and five can be necessary with only three underlying prizes. If the actual law gives zero probability to the ranking opposite to $u$, four suffice. The person may expect a uniformly smaller chance of all nonideal rankings. The only further liberty is to move some additional mass directly from the worst ranking to the best.

**Sufficiency.** At $+$ removing options can only lower the informed payoff, and at $-$ it can only raise it. Thus (8) gives $F\le qA$ in (S).

### A proof using actual lottery comparisons

Use the finite zero-total-mass vectors of §4. Any finite list in a comparison becomes a list of lotteries by common translation and positive scaling. For example, over the finite support take the common base vector with coordinates one plus the sum of the absolute changes at each coordinate. Add the desired vector to this base and divide by the total base mass. All utilities see the same positive scale on differences. Since offers at all positive fees are available, (S) is unchanged by this scaling.

In the constructions below a vector with informed value $-a$ has loss $a$. Choose vectors $z,d$ with $u(z)=1$ and $u(d)=0$. For a live index $v$ write

$$
 C_+=\{v(d)>0\},\qquad C_-=\{v(d)<0\},\qquad E=C_+\cap\{v(z)<0\}.
$$

The sets vary with the vectors. The following limiting gains can be tested with at most five options for any $a,b>0$. In each case retain $N$, and add two or three vectors to obtain the unrestricted $M$. The gain is informed loss on $M$ less informed loss on $N$.

**One part of a halfspace against the whole.** Fix $T>\max(a,b)$, let $n$ tend to infinity and take $i,j$ in $\{0,1\}$. Use

$$
 \begin{aligned}
 N&=\{0,\ -bz+jbn d,\ -Tz-n^2d\},\\
 M&=N\cup\{n^2d,\ -az+(n^2+ian)d\}.
 \end{aligned}
$$

On $C_+$, loss in $M$ tends to $a1_E$ for $i=0$ and $a$ for $i=1$. Loss in $N$ behaves the same way with $b,j$. On $C_-$ both select the item of loss $T$ eventually. On $v(d)=0$ the two menus have the same highest and lowest informed levels and give the same outcome value, including at ties. Both orientations of the contrast of $E$ with $C_+$ are therefore available.

**One halfspace against the other.** Keep

$$
 N=\{0,-bz-nd,-Tz-nd/2\},\qquad
 M=N\cup\{-az+nd,-2nd\}.
$$

On the positive side the losses tend to $a$ and zero, on the negative side to zero and $b$. At zero they agree. This tests $a1_{C_+}-b1_{C_-}$, and replacing $d$ by $-d$ reverses the comparison.

(S) passes to these limits. The losses before rescaling are bounded, and its allowed region $\{F\le0\}\cup\{A\ge F\}$ is closed. Zero coefficients are available by another limit. For any two events compared in both orientations, let the weight on one tend to zero to get $\nu(B)\le\mu(B)$ for each. Setting actual gain to zero and testing both orientations gives equal ratios of forecast to actual probability whenever both actual probabilities are positive.

Thus $\nu$ restricted to $C_+$ is proportional to $\mu$ there. To verify the claim beyond the displayed tests, normalize $v$ by $v(d)=1$ on $C_+$, subtracting its value at a fixed reference prize. Moving $z$ by multiples of $d$ gives every strict threshold for $v(z)$ on this normalized slice. Scaling and reflection give all thresholds for any zero-mass vector on which $u$ is nonzero. Adding a vanishing multiple of $z$ and taking a limit of characteristic functions covers all remaining vectors. Projection uniqueness gives every finite joint law of the normalized evaluations. A countable dense prize set generates the Borel information. The proof for $C_-$ is the same.

The two halves have a common proportionality factor. All nonzero directions $d$ with positive mass off their zero set give the same factor. If two such regions overlap in positive mass, this follows by restriction to the overlap. Otherwise the direction $d+d'$ connects them. A countable collection of these regions covers the nonpolar rankings. Indeed take reference prizes $p_0,p_1$ with distinct $u$-values and normalize $z$ as their lottery difference divided by its informed value. For every prize $c$ in a countable dense set use $d_c=\delta_c-\delta_{p_0}-(u(c)-u(p_0))z$. An index annihilating all of these is affine in $u$. This proves $\nu=q\mu$ off the two poles for some $0\le q\le1$.

**The opposite ranking.** If actual nonpolar mass is positive choose $d$ with $\mu(C_-)>0$. Take

$$
 N=\{0,-bz-nd\},\qquad M=N\cup\{-(a+b)z,2nd,-2nd\}.
$$

The limiting gain is $a1_{\{v(d)=0,\ v(z)<0\}}-b1_{C_-}$. Setting its actual expectation to zero bounds the forecast mass of the first event by $q$ times its actual mass. Cancel the nonpolar part to obtain $\nu(\{-\})\le q\mu(\{-\})$. If there is no actual nonpolar mass, there is none under the forecast either. Selling removal of $-z$ from $\{0,-z\}$ gives $\nu(\{-\})\le\mu(\{-\})$, so $q=1$ works. Total mass now gives (8).

### Why four suffice in the absence of the opposite ranking

Here is a way to use only finite lotteries even when the set of prizes is infinite. Choose one informed-neutral direction $d$ whose evaluation is nonzero almost surely off the two poles under both laws. For this auxiliary direction allow a countable sum. Normalize the $d_c$ above to total variation at most one. Add them with independent continuous coefficients bounded by $2^{-j}$ for the $j$th term. At any fixed nonpolar ranking one summand with a nonzero coefficient in the evaluation makes exact cancellation a null event. Fubini gives a single direction with the desired property.

Use its finite partial sums $d_n$ in the menus above. For almost every nonpolar ranking the sign stabilizes and the magnitude is bounded away from zero for that ranking. Both poles give exact zero throughout. First take $N=\{nd_n,-nd_n\}$ and add $-z$ to get $M$. The gain tends to $1_{\{-\}}$. Thus zero actual mass there forces zero forecast mass.

In the first two constructions remove the item with informed loss $T$. The limits are unchanged almost surely since only $+$ remains on the boundary, and the informed best is retained. They use at most four options. Apply the first construction with any fixed finite $z$ and all finite shifts $z+t d_j$ at fixed $j$ before sending $j$ to infinity. Distribution functions on the slice follow at continuity points by bounded convergence, which determines all atoms as well. The proportionality argument therefore needs only this one direction. This also works in the elementary finite-prize case by choosing a generic informed-neutral direction once.

### Sharpness with three prizes

Let $u,w$ be independent modulo constants. In order from most to least aligned take $v_0=u,\ v_1=u+w,\ v_2=-u+w,\ v_3=-u$. The middle comparison follows from $v_1=2u+v_2$. The actual probabilities are $(0,1/4,1/4,1/2)$ and the forecast probabilities $(5/8,1/8,1/4,0)$.

Write $G_i$ for the gain from a proposed reduction at $v_i$. Always $G_0\le0\le G_3$. A harmful sale requires $F>A$ and $F>0$, so

$$
 G_1<5G_0-4G_3,\qquad G_1+2G_2>-5G_0 .
$$

Therefore $G_1<G_0$ and $G_2>G_3$. Informed values on any fixed menu decrease weakly along this chain. Consequently the values in $N$ must drop strictly from state zero to one and again from two to three. This requires at least three retained items. The two middle unrestricted winners differ in informed value, one strictly above and the other strictly below the corresponding retained winners. Both must be removed. This requires at least five items in $M$.

For attainment, specify vectors by their $(u,w)$ values. Take $N=\{(0,0),(-5,10),(-10,0)\}$ and add $(-1,11),(-8,11)$ to get $M$. The gain vector is $(0,-4,3,0)$. The buyer forecasts $1/4$ and receives $-1/4$ before the fee, in the common scale prior to converting the vectors to lotteries. Thus a price of $1/8$ on that same scale yields a harmful purchase. $\square$

## 6. Complete commitment can require a larger test

Consider only a promise to replace the live menu with its informed best option. Its value is the difference between the informed optimum and the value of leaving the menu open. Thus a harmful purchase at some positive price exists exactly when the forecast value of the menu is below its actual value. This is exactly the failure of the weak optimism test in §4.

Here is a different question about size. If some complete commitment is worth less than the buyer would pay, **how many options are needed in a menu that directly exhibits the error?** This concerns the sign of the direct comparison. Exact cardinal prices on smaller sets might allow an analyst to infer the answer indirectly.

**Theorem 6.** In the common-price model of §1 with $d\ge2$ independent attribute differences, the sharp bound is $d+2$ options. One option can have an informed cost of one and all the others a cost of zero, before common rescaling. In one dimension two options suffice. The lower bound for $d\ge2$ permits smooth compactly supported actual and forecast densities. In this money model the normalized error is the positive part of forecast loss minus actual loss divided by a menu's positive informed cost range. Its supremum can approach one even when every menu of at most $d+1$ passes. If the nonzero forecast directions are supported on a countable set, three options suffice in every dimension.

This differs from §1. A partial commitment can expose errors by exchanging one particular loss for another. A complete commitment instead compares the entire live loss to a guaranteed informed optimum.

### A four-option example for two attributes

Let the change in tastes be uniform in angle. The person expects its radius to be one. The actual radius is equally likely to be $\cos(20^\circ)$ or two, independently of angle. For **every** menu of at most three options the forecast loss is at most the actual loss. With four the person can pay nine to avoid a forecast loss of 11.11 and save only 6.95.

In units of 100 points let the bad option have constant score $-1$. The other three have zero informed cost and live scores

$$
 -\frac{w_1}{\cos 20^\circ},\qquad
 -\frac{w_1/2+(\sqrt3/2)w_2}{\sin10^\circ},\qquad
 -\frac{w_1/2-(\sqrt3/2)w_2}{\sin10^\circ}.
$$

The bad option wins only when all three are below $-1$. At radius one its winning angles lie within 20 degrees of the first axis. At the smaller radius it never wins. At radius two its half-angle is $30^\circ-\arcsin(\sin(10^\circ)/2)$. The forecast loss is $100/9$. The actual loss is $100(30^\circ-\arcsin(\sin(10^\circ)/2))/360^\circ$, about 6.95. The buyer expects to gain 2.11 at price nine and loses about 2.05.

Why do all smaller menus pass? In the plane, a boundary between two winning options in a three-option menu is a line or a half-line. It cannot be a bounded segment. Consider a line at distance $h>0$ from the origin. If it meets the annulus between radii $a=\cos(20^\circ)$ and one, the visible angular length there is at most twice the one-sided length. Any half-line along it that hits the inner annulus also includes at least one whole outward crossing of the annulus between one and two.

For $0<h\le a$ the ratio of the one-sided inner to outer length increases with $h$. Indeed the common angular kernel is $h/(r\sqrt{r^2-h^2})$ at radius $r$. Raising $h$ increases this kernel proportionally more at smaller radii, by direct division. For $a\le h\le1$ the inner length falls while the outer increases, using $\arccos h$ and $\arcsin h-\arcsin(h/2)$. The worst case is $h=a$. Even there the full inner length is $40^\circ$ and a single outer crossing exceeds $41^\circ$. The two annuli have opposite survival differences of equal magnitude. At every boundary, the contribution from the outer crossing covers the inner one. Summing the losses at the boundaries proves the claim, by the argument below. The fourth option is what permits a bounded boundary.

### Sufficiency in every dimension

With the common price unit, alignment means moving toward zero along a ray. An informed loss is nondecreasing along every ray, since comparing the maximizing inequalities at two radii shows that the selected cost cannot fall as the radius rises. It is enough to check that $\mu$ assigns at least as much mass as $\nu$ to every radially outward event, meaning an event that contains all larger radii along each of its directions.

One low option of score $-1$ together with high options of scores $-a_i\cdot w$ creates a unit loss exactly on

$$
 \bigcap_i\{a_i\cdot w>1\}. \tag{9}
$$

In dimension one these tests with one inequality give all outward tails on the two sides. For $d\ge2$, take $d$ inward normals of an open simplicial cone and multiply them by a factor tending to infinity. Add a final test $e\cdot w>r$ with $r>0$ and $e$ the central unit direction of the cone. Taking limits in (9) compares the two probabilities of falling in that cone beyond the indicated plane. There are $d+1$ high options.

For clarity, use cones of positive solid angle shrinking about one direction and average their rotations, with nonnegative continuous weight $f$ evaluated at each rotated center. Divide by the fraction of the sphere covered by the cone. For each $w\ne0$ the resulting weighted test converges to

$$
 f(w/\|w\|)\,1_{\{\|w\|>r\}}.
$$

This follows by rotation invariance and uniform continuity. Equality at radius $r$ always fails the strict plane test. At zero the test vanishes. The bound $\max f$ permits integration. Regularity of finite measures on the sphere now gives the comparison on every angular Borel set at each radial threshold.

Disintegrate the two laws away from zero against the sum of their angular marginals, including the angular density in each radial submeasure. The tail comparison holds almost everywhere simultaneously for rational thresholds. Monotone limits give all open and closed outward tails. Each section of a radially outward event is such a tail. Integrating proves sufficiency. The test need not know the direction of an atom. Strict halfspace tests can be approximated from inside pointwise by taking rational coefficients within $\epsilon^2$ of $(1-\epsilon)a_i$ and sending $\epsilon$ to zero.

For countably supported nonzero forecast directions the observer can work one direction at a time. At a direction $e$ and radius $r>0$, take two high options with vectors $e/r\pm k n$, where $n$ is a unit vector perpendicular to $e$. Choose it so no other nonparallel directions of positive combined measure lie in its orthogonal hyperplane, up to a null set. This is possible by Fubini. As $k$ tends to infinity the intersection in (9) selects just the desired ray above $r$, almost surely. Compare each forecast ray and sum. The extra actual rays can only increase actual loss. Two options need not suffice. For example, let actual mass split equally over $e_1+e_2$ and $e_1-e_2$ and forecast mass split equally over $e_1$ and zero. Any positive-threshold halfspace containing $e_1$ contains at least one actual point. Two simultaneous halfspace tests can isolate $e_1$.

### Why $d+1$ options can miss almost the entire error

Use a uniform direction independent of a radius supported in a few thin shells. Write

$$
 D(r)=\Pr_\mu(\text{radius}>r)-\Pr_\nu(\text{radius}>r).
$$

Choose a small number $\delta>0$. Put actual mass $1-\delta$ just above $1-\eta$ and forecast mass $1-\delta$ just below one, on disjoint intervals inside $[1-\eta,1]$ with the actual interval first. Put the remaining forecast mass just below two but above one and the remaining actual mass just above three. Smooth bump densities on the four intervals suffice. Then $D$ is negative only in $[1-\eta,1]$ and equals $\delta$ on $[2,3]$. A radial threshold between the two inner intervals gives an alignment deficit of $1-\delta$.

To calculate actual loss minus forecast loss, follow a ray from zero. Each switch between winning affine scores adds a nonnegative jump $J$ in informed cost. A switching facet $F$ in a plane at distance $h>0$ from zero therefore contributes

$$
 \frac{J h}{|\mathbb S^{d-1}|}\int_F D(\|w\|)\|w\|^{-d}\,d\mathcal H^{d-1}(w). \tag{10}
$$

The radial projection onto the sphere multiplies surface area by $\|w\|^{-(d-1)}$ times the incidence cosine $h/\|w\|$. Each ray meets this plane at most once. Integrate the probability of reaching its crossing. This proves (10). A plane through zero changes no informed cost. For generic affine scores rays hitting several boundaries simultaneously have angular measure zero. Remove duplicate scores and use generic perturbations for other degeneracies. The limiting laws have no ties of positive probability between distinct affine scores, so bounded convergence suffices. This last argument applies also to uniform circles in the example above.

With at most $d+1$ options, the facet in its $(d-1)$-dimensional plane is restricted by at most $d-1$ further inequalities. It has a nonzero recession direction. If their normals fail to span, take a common null direction. Otherwise solve for a direction making all inequalities looser. Every line in this direction that meets the inner shell inside the facet continues inside it to arbitrary distance.

On each such line the total length inside the inner shell is at most $2\sqrt{2\eta}$, by the chord formula. The length inside the outer shell $[2,3]$ is at least one. Thus its contribution to the integral in (10) is nonnegative as soon as

$$
 2\sqrt{2\eta}\,(1-\eta)^{-d}<\delta\,3^{-d}.
$$

Take $\eta$ small enough. Fubini within the facet and summation over facets prove that all the small-menu comparisons pass, even though the normalized error is arbitrarily near one. This establishes sharpness. The construction lets the two inner shells become very close. It supplies no uniform separation in the size of live utility differences. $\square$

### What the money unit changes

With unrestricted lottery rankings, four physical prizes suffice to remove any uniform size bound for the complete-commitment test. Work in the three-dimensional space of utility indices modulo constants. Draw $2N$ equally spaced directions on a circle in the plane orthogonal to $u$. Let actual mass $1-\alpha$ be uniform on the even points, with mass $\alpha$ at $-u$. Put the forecast mass $1-\alpha$ on the odd points and $\alpha$ at $u$.

Normalize any menu with at most $k$ items to have informed loss between zero and one, attaining both. Around the circle its winning value can change only at the supporting edge directions of the polygon of projected alternatives. There are at most $k$ such directions, including a segment's two exceptional normals. At each angle with a unique supporting vertex the rule for ties among items projecting to it is fixed. Pair each even point with the next odd one. At most $k$ of the disjoint short arcs contain an exceptional direction. The difference of the two circular averages is therefore at most $k/N$ in absolute value. The polar atoms contribute $\alpha$ to actual loss minus forecast loss. Choose $N$ large enough for every small test to pass.

A menu of $2N$ items can put a matching vertex in each direction, assigning high informed value to the even vertices and low value to the odd ones using the independent $u$ coordinate. Common translation and scaling make them lotteries. This gives normalized forecast loss minus actual loss $1-2\alpha$. The common positive price direction is a substantive assumption behind Theorem 6.

## 7. Interpretation and verification

**What a decision maker learns.** An offer to take away two opportunities is a new choice. The loss avoided by closing one avenue cannot be added to the loss avoided by closing the other. The person may move to a different alternative precisely in the states they underestimate. The test in §2 checks the risky substitution without requiring a report about internal motives.

**Limits.** The fixed-state results require stable preferences over the same consequences, the specified tie rule, and transferable comparisons with the upfront fee. A new file, label or restriction could itself change perceived payoffs or available information. The candidate counterexamples need the ability to construct the indicated choices. A small menu can be difficult to find. If the person learns their priorities privately and people with different priorities select different contracts, aggregate demand alone does not identify who benefits. A separate study of private learning treats that problem separately. An estimate of benefit provides no permission to impose a restriction.

### Prior work

**Partial commitment.** [Heidhues and Kőszegi](https://www.wiwi.uni-bonn.de/koszegi/futile.pdf#page=1) analyze costly attempts at control that fail. [Ahn, Iijima, Le Yaouanq and Sarver, earlier working paper, §6, Theorems 6 and 7](https://cowles.yale.edu/sites/default/files/2022-09/d2074.pdf#page=30) already show that a harmful voluntarily selected subset exists for a class of strictly naive deterministic Strotz decision makers, and explain why complete commitment differs. [Footnote 20 in the published paper](https://eml.berkeley.edu/~dahn/AILS_naivete.pdf#page=16) explicitly warns about partial restrictions. Theorem 1 uses a common money direction. Theorem 5 permits arbitrary probability laws over expected-utility rankings without assuming optimism.

**Frequency naivete.** With a single nonideal ranking, Theorem 1's forecast is the optimistic case of [Eliaz and Spiegler's model](https://academic.oup.com/restud/article-abstract/73/3/689/1577344), called frequency naivete in [Ahn et al., working paper, Definition 9](https://cowles.yale.edu/sites/default/files/2022-09/d2074.pdf#page=16). If a temptation arrives with probability $s>0$ and the buyer predicts $\hat s\le s$, then $q=\hat s/s$. What needs proof is that **the same fraction across all departures is necessary** for safety with a common money direction. [Footnote 30 of that working paper](https://cowles.yale.edu/sites/default/files/2022-09/d2074.pdf#page=29) sets the deterministic harmful-subset theorem apart from the results with straightforward random extensions. Its conclusion cannot extend to every strictly naive random buyer. With $0<q<1$ and a nonideal ranking of positive probability, a person can want some commitment, underestimate the need for it and still benefit from every restriction they actually buy.

**Order and learning.** [Dekel and Lipman, Lemma 5 and Appendix C](https://sites.bu.edu/blipman/files/2021/10/randomselfindulgence2012.pdf#page=20) recover upper-set comparisons from menu values in a finite prize space. [The Ahn et al. supplement, §S.1.1](https://sites.duke.edu/toddsarver/files/2021/07/AILS-naivete-supplement.pdf#page=2) reduces a common finite-dimensional span of indices to a finite prize set. Their article leaves the reverse inference from prices to order for arbitrary support open. Section 4 uses compact pieces of two probability laws and finite maxima and minima of strict tests. The coupling identity itself is established optimal transport theory.

**Empirical context.** [Sadoff, Samek and Sprenger](https://academic.oup.com/restud/article/87/4/1954/5491757) compare different welfare criteria in food choices. [Carrera and colleagues](https://www.nber.org/papers/w26161) study selection into gym attendance commitments and their welfare effects. Those applications motivate the distinction between demand and benefit. The numerical examples here are constructions, with no estimates from either study.

### Verification

[Calculations](safe_deletions.py) reproduce the finite examples and check the price and probability bounds. [Policy algebra](PolicyPrices.lean) covers the four-option exchange and the five-option counting argument. [Quantitative checks](SaleMargins.lean) cover the price bounds and measurement inequalities. [The two-level construction](TwoLevels.lean) verifies the compact separation and comparison between upper-event deficits and finite tests on a vector space of changes, plus a finite lottery conversion. The applications to laws of utility functions, geometric limits, probability couplings and the complete menu-size arguments are written proofs. The [verification output](safe_deletions.txt) records the checks. These results await independent review. The literature comparison does not certify priority.
