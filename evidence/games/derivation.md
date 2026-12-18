# Two people who see every move

**Can an analyst certify the best exact equilibrium payoff of a discounted two-person repeated game if every action is observed?** We give a negative answer when players may independently randomize their actions. It already applies without public lotteries. It survives the addition of an independent public draw before play on every date. All information about actions in these two games arrives at precisely the same time.

The mechanism is a set of linear constraints on how often each person can use particular actions. An alternative row pays according to the other person's realized column. To make the row unattractive, a continuation value must cover its expected payment. The other person has similar claims on the row distribution. On a curved payoff boundary the two collections of linear bounds bind simultaneously. At that boundary, full observation of today's actions forces an entire list of precisely specified bilateral promises tomorrow. This is how just two payoffs can transmit a calculation through ordinary repeated play.

## 1. Result and scope

A fixed finite row menu and a fixed finite column menu are reused every date. Payoffs in the stage table are rational. Both players use discount $d=1/16$. Values are normalized by $1-d$. They choose simultaneously and independently conditional on public history. Every action pair is then public. There is no hidden action after the period, external state, recommendation device or other signal. In the first version there is no public randomizer. In the second, the players also observe a common independent uniform draw at the beginning of each date, including the first. Each person can know the opponent's equilibrium strategy. A unilateral change of the current probability distribution is not itself an observable move. The only evidence after choice is the realized action pair.

Let $M$ be player 1's best exact subgame-perfect equilibrium payoff, and $M_f$ the supremum using finite public rules. The latter have finitely many public instructions, each with an independent mixed prescription. Without public lotteries the next instruction is a deterministic function of that instruction and the observed action pair. With them allow arbitrary transition lotteries and an opening lottery. Probabilities need not be rational.

**Theorem 1.** There is a fixed format of tables, with only two of player 1's payments varying affinely in one rational parameter, for which no algorithm can always estimate $M$ within $1/50$. The high case is $13/20$, attained in subgame-perfect equilibrium. In the low case even every Nash equilibrium gives player 1 at most $3/5$. Deciding whether the maximum reaches $5/8$ is therefore impossible. These claims hold in both versions of public randomization. A known stationary stage Nash equilibrium gives both players their worst equilibrium payoffs simultaneously.

**Theorem 2.** A second fixed format always gives $M=13/20$, but has $M_f=13/20$ if the encoded computation halts and $M_f\le3/5$ otherwise. Again this separation holds with and without the additional public draws. The high finite case is attained. The low finite bound allows all public lotteries over a finite list.

The units in these statements make the inequalities easy to see. The stage payments can all be put in $[0,1]$ by one fixed positive affine change of units, with a fixed positive accuracy still impossible. The proofs allow arbitrarily large but fixed finite menus. The small table of a particular prisoner's dilemma, pure prescriptions after public draws, approximation of incentives and computing *some* equilibrium are separate questions.

We first specify the finite object to be realized. Sections 3–6 compile it into one two-person stage table and prove an upper bound for **all** equilibria, including any that use test actions. Section 7 uses the object for computation. The input changes neither the alphabet nor the observation rule.

## 2. A finite list of requested promises

Put
$$
              f(x)=2-x-(x-1/4)_+^2,\qquad Z(x)=(x,f(x)).
$$
On $[0,1]$ the function is concave, strictly decreasing, and its slope in absolute value is between $1$ and $5/2$. Each point strictly to the right of $1/4$ has a supporting line touching only there. We will prove that every equilibrium payoff satisfies $y\le f(x)$ and that contact at a designated amount forces contact at all of its requested successors.

There is a finite list of computational intervals indexed by $i=0,\ldots,N-1$. Set $w=1/(10000N)$ and use
$$
             U_i(s)=0.48+2iw+ws,\qquad 0\le s\le1.
$$
They are separated even at their endpoints and lie below $0.481$. A computational label has a closed subinterval of one such interval as its domain. It can require up to two successor first coordinates $U_j(l s+h)$ on that domain, with rational coefficients, $|l|\le7$ and $0\le ls+h\le1$. A singleton domain is allowed. Several labels can have the same domain. Extra guards in §7 can restrict when a label is usable. There is one distinct opening label with domain $\{13/20\}$ requesting the fixed starting amount. Its request can be constant.

Add two auxiliary intervals
$$
              Q=[0.400,0.401],\qquad L=[0.120,0.130].
$$
There are two labels for each, with domains its two closed halves. When we specify the doubling request on a half of $[a,b]$ it means $a+(b-a)(2s-j)$ for the local fraction $s=(x-a)/(b-a)$ and half $j=0,1$. Both choices are allowed at a tie. A final anchor supplies $Z(0)=(0,2)$.

### Auxiliary requests and weights

Every label other than the anchor comes with rows $0,1,\ldots,k$. Write $[\ell,H]$ for its domain, $c$ for a fixed rational reference point in that domain, and $x_i(x)=a_i+s_i(x-c)$ for the child requested on row $i$. Here subscripts denote roles inside the current label, independently of the numbering of intervals. One may use the midpoint throughout. In the worked example it is convenient to take the left endpoint at the two $Q$ labels and particular rational reference points at computational labels. Use the midpoint on the two $L$ labels. These choices remain fixed across all inputs. Row 0 always requests $x$ itself. Positive rows have weights $\theta_i>0$ summing to one.

For an opening or computational label, give each of its specified requests weight $1/1024$. Add a row requesting $0.4005+2(x-c)$ in $Q$. At the two $Q$ labels instead use their own doubling request for that row, with no computational rows. The weight for this row in either case is
$$
                   \theta_Q=\frac{1-\sum_j\theta_j s_j^2}{4},       \tag{1}
$$
where the sum is over the specified computational requests only, possibly empty. This is positive. Add a final row of weight $\theta_L$ equal to the remaining mass, with $a_L=0.125$. Write $m(x)=1+2(x-1/4)_+$. Use slope
$$
              s_L=\frac{m(c)-\sum_{i\ne 0,L}\theta_i m(a_i)s_i}
                               {\theta_L}.                          \tag{2}
$$
The midpoint image $0.4005$ in the formula for computational requests is replaced at a $Q$ label by the actual doubling image of $c$ in (2). Here $\theta_L>0.74$ and $|s_L|<4$, since the two computational terms have combined magnitude below $0.021$, the $Q$ term is below $0.66$, and $m(c)\le1.8$. The request stays in $L$. At either $L$ label use just two positive rows, its own doubling request and the constant zero, each with weight $1/2$.

Every requested point belongs to its indicated interval. Each $s_i$ has magnitude at most seven. Every domain has radius at most $1/400$. These choices give the identity
$$
          \sum_{i>0}\theta_i[f(x_i(x))-f(a_i)]=f(x)-f(c)
                                    \quad (\ell\le x\le H).         \tag{3}
$$
Indeed outside $L$ the quadratic coefficients agree by (1) and the first derivatives at the reference point agree by (2). At the $L$ labels both sides are linear with slope minus one. This auxiliary use of a linear portion supplies every needed payment **without an exogenous lottery**. The positive row requesting zero will also prevent the upper bound from holding with positive error.


## 3. The stage game

In this section every table entry denotes **current contribution** $(1-d)g$ to normalized payoff. Thus the input stage utility is the stated amount divided by $1-d$. Put
$$
        D=1/20,\qquad \pi=1/2,\qquad M_0=10000,\qquad J=200 .
$$
Each player can play Safe, which always pays that player zero, whatever the other does. Each other action belongs to one label, and is either regular or a test. The anchor has one regular action for each player, paying $(1-d)(0,2)$ when paired. It has no tests.

Every other label has the rows of §2 as its regular actions of player 1. Player 2 has two regular columns, zero and one. Use $r$ for the conditional probability of column one among these regular columns. The intended probability at the promised first coordinate $x$ is
$$
                         r_*(x)=1/2+20(x-c).
$$
Throughout the domain $0.45\le r_*(x)\le0.55$. Set
$$
 \begin{aligned}
       b_i&=(1-ds_i)/20,\\
       A_i(r)&=c-d a_i+b_i(r-1/2),\\
       B_0&=(1-d)f(c)-\pi D,\\
       B_i&=B_0+D+d[f(c)-f(a_i)]\qquad (i>0).
 \end{aligned}                                                       \tag{4}
$$
The regular cell $(i,j)$ of that label pays $(A_i(j),B_i)$. In particular the second player's current payment is independent of the regular column. Every $b_i$ is positive and at most $23/320$. We have
$$
                  A_i(r_*(x))+d\,x_i(x)=x .                        \tag{5}
$$

Against a regular column of this label, a row test pays the tester an affine function of the column bit, implemented by its two endpoint values. Use the following three tests
$$
             \ell,\qquad c+(r-1/2)/20,\qquad
                          H+(r-r_*(H))/4 .                           \tag{6}
$$
The first test of the opening label is called special. Two computational labels will have one extra row test each in §7.

Against the regular rows of the label, give the column player a test for each $i>0$. If the conditional distribution on regular rows is $p$, the test pays the affine amount
$$
                     f(c)+\frac{D}{1-d}\left(\frac{p_i}{\theta_i}
                                                        -\pi\right). \tag{7}
$$
Use its vertex values on the individual rows. At the opening include the special column test paying $f(13/20)$ against every regular row.

**All remaining entries.** For each player separately, Safe gives zero. A regular or test action facing anything other than a regular action of its own label pays $-M_0$, except that a special test in this situation pays $-M_0+J$. Thus against a test even the other player's regular action of the same label pays $-M_0$. If both test, both pay the corresponding large losses. At a mismatch use the rule for each player's actual action. This specifies every cell, including encounters with Safe. The two special tests' smaller mismatch losses will rule out contamination of the opening by even a very unlikely test.

All first-player current contributions are at most $15/16$, including (6) and the extra tests below. For example the largest endpoint of the last test in (6) is bounded by $0.65+0.55/4$. All second-player contributions are at most 60, since $\min\theta_i\ge1/1024$ and $f\le2$. Hence total normalized payoffs are bounded above by $1,64$. In equilibrium both are nonnegative, since each can choose Safe forever. Perpetual Safe is a stage Nash equilibrium attaining both lower bounds simultaneously.

## 4. How to deliver a whole curve

Use within each regular label
$$
  F_i(x)=B_i+d f(x_i(x)),\qquad
  \rho(y)=\pi+\frac{1-d}{D}(y-f(c)).
$$
By (3)–(4), for all $x$ in the domain,
$$
 \sum_{i>0}\theta_i[F_i(x)-F_0(x)]=D,\qquad
 F_0(x)+\rho(y)D=d f(x)+(1-d)y .                                    \tag{8}
$$
Each difference in the first identity is strictly positive. It equals $D$ at the reference point and changes by at most $d(5/2)(7+1)/400<D$. Also $0<\rho(f(x))<1$, since $|f(x)-f(c)|\le(5/2)/400$.

Suppose all requested graph points of a label are available, including its return to itself, and that each extra guard at $r_*(x)$ pays at most $x$. Use the columns with probability $r_*(x)$ for one. Use each row $i>0$ with probability $p_i=\theta_i\rho(f(x))$ and row zero for the remainder. The players randomize independently. After every pair of these regular actions use the child $Z(x_i(x))$ indicated by the actual row, irrespective of the column. After any other cell continue with perpetual Safe.

Player 1 earns $x$ with every regular row by (5). Player 2 earns $f(x)$ with either regular column by (8). The three row tests pay at most $x$, with the middle binding. All tests (7) bind. The special tests at the opening bind too. All changes to another label lose. Any departure to Safe gives zero. The anchor can be repeated forever with the same response to a departure.

These are instructions for constructing a recursive equilibrium on **any** closed collection of requests. No assumption that a self-request has already been implemented is needed. The stated bounded values solve the discounted equations and equal the actual values by iteration. After every history each prescribed action is a best response. The usual discounted one-period argument excludes arbitrary deviations. At every reached history the two pure actions are observed in full, so the instruction can be updated by their realized pair. The construction is subgame perfect and uses no public draws.

In particular all auxiliary requests are available. Doubling the local fraction remains in the same interval. At $L$ the additional branch goes to zero, and at $Q$ it goes into $L$. If the initial fraction is rational, the doubling paths under a fixed tie rule are eventually periodic, including endpoints. Thus every rational auxiliary request has a finite implementation. The two auxiliary families need only finitely many further rational requests on each such path.


## 5. Why arbitrary mixing cannot bypass the tests

Consider first a public instruction where the current choices are best responses, either on an equilibrium path or in a subgame. Write the actual values as $(x,y)$. Each action played with positive probability earns its player's value. After an unused action the deviator can secure zero from the next date by choosing Safe forever. We use this guarantee even for Nash equilibrium.

### 5.1. Isolating a label

If a non-Safe action is played with positive probability then the opponent must choose regular actions of that label with probability greater than $1/2$. Otherwise the action earns at most $60/2+(-M_0+J)/2+d\cdot64<0$, contradicting the guarantee. This assertion holds for test actions too. Applying it in both directions and using disjointness, either both play Safe or both mix within one label, possibly including tests and Safe. There is positive regular probability for each, and no other label is used.

At this label write $\alpha<1/2$ for the total nonregular probability of the row player, $\gamma<1/2$ for that of the column player. Conditional on regular play use $p,r$ for their respective distributions as in §3. For the purposes of the calculation put
$$
         X=\frac{x+M_0\gamma}{1-\gamma},\qquad
         Y=\frac{y+M_0\alpha}{1-\alpha}.                            \tag{9}
$$
These are auxiliary numbers. They satisfy $X\ge x$, $Y\ge y$, $X-x\ge M_0\gamma$ and $Y-y\ge M_0\alpha$.

For any supported regular row $i$, write $u_i,v_i$ for the continuation means of players 1 and 2 given this row and a regular column, averaging over the latter. The two regular-value equations at a nonanchor label imply
$$
 \begin{aligned}
              X&=A_i(r)+d u_i+d e_i,\qquad
                         0\le e_i\le\frac{\gamma}{1-\gamma},\\
              Y&=\sum_i p_i (B_i+d v_i)+d e,\qquad
                         0\le e\le\frac{64\alpha}{1-\alpha}.
 \end{aligned}                                                       \tag{10}
$$
The errors are the contributions of continuations when the opponent is not regular. The current losses on such cells have already been removed in (9). Terms indexed by unused rows are omitted. In particular $X<1$ since $A_i(r)\le0.65+23/640$ and $d(u_i+e_i)\le2d$. The same bound holds at the anchor using zero instead of $A_i$.

By deviating to any test and taking zero thereafter, (6) is bounded above by $X$ and each (7) is bounded above by $Y$. These inequalities give, with $\bar x=\min(X,H)$ in the label domain,
$$
 \begin{aligned}
 r&\le r_*(\bar x)+4(X-\bar x),\\
 p_i&\le \theta_i\rho(Y) \quad(i>0).
 \end{aligned}                                                       \tag{11}
$$
For the opening there are also the stronger bounds
$$
          X\ge13/20+J\frac{\gamma}{1-\gamma},\qquad
          Y\ge f(13/20)+J\frac{\alpha}{1-\alpha}.                    \tag{12}
$$
They use the two special tests' payments $-M_0+J$ against every nonregular opponent action, including Safe. This is the reason for treating them separately.

### 5.2. Bounding the graph error

Let $E$ be the largest positive excess of $y$ over $f(x)$ on equilibrium post-draw instructions, or zero if no excess is positive. For the moment take the compact set of subgame-perfect public payoffs with public lotteries, including all their admissible post-draw decompositions. Section 6 below justifies this envelope for Nash payoffs too. By concavity every conditional mean satisfies $v_i\le f(u_i)+E$.

Put $\Delta=X-\bar x\ge0$. From (5), (10) and (11) we get
$$
       d(u_i-x_i(\bar x))=\Delta-b_i(r-r_*(\bar x))-d e_i
                           \ge \tfrac{7}{10}\Delta-d e_i.
$$
Here $1-4b_i\ge57/80>7/10$. Since $f$ is decreasing with slope magnitude between one and $5/2$ on the relevant interval,
$$
     B_i+d v_i\le F_i(\bar x)+dE-\tfrac7{10}\Delta+
                                        \tfrac52 d e_i .            \tag{13}
$$
For example, bound a positive displacement using the lower slope magnitude and a negative displacement using the upper one. If $\Delta=0$ and $r<r_*(\bar x)$, there is a further strictly positive deduction for every supported row.

The differences $F_i-F_0$ for $i>0$ are positive. Thus even if some rows are missing, (8) and (11) give
$$
        \sum_i p_i F_i(\bar x)
        \ \le\ F_0(\bar x)+\rho(Y)D
        \ =\ d f(\bar x)+(1-d)Y.                                   \tag{14}
$$
Equality requires all the inequalities for the positive rows in (11) to bind. Combining (10), (13) and (14) and dividing by $d$ yields
$$
   Y-f(X)\le E-\left(\frac{7}{10d}-\frac52\right)\Delta
          +\frac{5\gamma}{2(1-\gamma)}+\frac{64\alpha}{1-\alpha}.    \tag{15}
$$
The coefficient of $\Delta$ is strictly positive. Returning to the actual values subtracts at least $M_0(\alpha+\gamma)$ from the left side of (15) since $f(x)-f(X)\ge X-x$. Every contaminated label therefore gives $y-f(x)<E$.

At the anchor the analogous regular equations have $X=d u_0+d e_0$ and $Y=(1-d)f(0)+d v_0+d e$. Concavity gives $Y-f(X)\le dE+(5/2)d e_0+d e$. Returning to actual values again absorbs the two errors. At Safe against Safe the current amounts are zero, giving $y-f(x)\le dE-(1-d)f(0)$.

### 5.3. Why the weak error estimate is sufficient

Suppose $E>0$ and choose a post-draw maximizer. It cannot use the anchor or Safe. At an ordinary label or the opening it must have $\alpha=\gamma=0$, $x=\bar x$ in the label domain and $r=r_*(x)$. Every positive row bound in (11) must bind, by strict positivity of the differences in (14). Since $y>f(x)$ this implies $\rho(Y)>0$. Thus every positive row is used. In particular, on each such row $u_i=x_i(x)$ and $v_i=f(u_i)+E$. This also requires equality in Jensen's inequality across all realized regular outcomes and future draws on that row.

From a curved label follow the row requesting $L$. Its mean first coordinate is in $L$. The graph is linear there, and its supporting line touches only $[0,1/4]$. Hence every successor post-draw term on that row, up to null events, has first coordinate in $[0,1/4]$ and has the same positive excess $E$. The only possible maximizing labels there are $L$ labels. From any $L$ label follow the positive row requesting zero. Its mean first coordinate is zero, so all its terms must have first coordinate zero and excess $E$. No ordinary label can maximize there and the anchor was already excluded. This contradiction proves
$$
                             y\le f(x) .                            \tag{16}
$$
The equality case of (15) is essential. The direct estimate for ordinary labels alone would merely say that the maximum excess does not increase.


## 6. What happens at equality

**A graph point in a code interval.** At any contact with $x>1/4$, the supporting line touches only that point. A continuation lottery producing the contact therefore uses the very same pair almost surely. At the post-draw instruction Safe is impossible and the anchor has $X\le2d<1/4$. Equality in §5 requires a regular label with $x$ in its domain, $r=r_*(x)$ and every positive row played with probability $\theta_i\rho(f(x))>0$. Row 0 is positive as well. Each requested successor mean equals $Z(x_i(x))$. At every successor in a computational interval, or in $Q$, strict contact requires every reached term of the indicated mean to be that same point. Every extra guard must pass at the specified probability. Disjoint code intervals prevent another location from supplying the same point.

**The opening.** Even an attempt to use the opening imperfectly is impossible. If it occurs, (12) and the slope bound imply
$$
              Y-f(X)\ge J\left(\frac{\gamma}{1-\gamma}
                                 +\frac{\alpha}{1-\alpha}\right).
$$
Compare with (15) at $E=0$. Since $J=200$, both contamination probabilities vanish. The same inequalities require $x=13/20$ and $y=f(13/20)$. Thus the opening requires exact contact and initiates all of its requests. It cannot approach the contact from below in an equilibrium.

**All other labels.** At any nonopening instruction the first coordinate satisfies
$$
            x\le0.481+23/640+1/16 < 3/5 .                          \tag{17}
$$
Indeed use any supported regular row in that label. Its current contribution conditional on the regular columns is at most $c+23/640$, against other choices it is negative, and the continuation contributes at most $d$. At Safe or the zero anchor the bound holds as well. Thus opening is the only way to reach a large payoff, even by mixing across labels or using a public lottery.

**Envelope used for unrestricted strategies.** Let the initial box be $[0,1]\times[0,64]$. Take a mixed prescription and a continuation from the preceding set after each action pair of positive probability. Require each used row and column to give the same value as its player's average, and every other action to be no better even when only zero is credited for its future. Equivalently assign continuations from the preceding set at every cell, imposing ordinary one-period comparisons, since $(0,0)$ is always available off support. Keep both coordinates nonnegative and convexify. These sets are nested and compact. Use continuous polynomial best-response inequalities, compact mixed actions and at most three terms per opening lottery. Passing to subsequences of these finite decompositions shows their intersection decomposes using its own children. It therefore implements subgame-perfect play with public lotteries, by recursion. The set of possible post-draw decompositions with these child means is compact too. A parent may be viewed as an initial instruction with a degenerate opening draw. This justifies the maximum used in §5.

The envelope contains every Nash payoff with or without public draws. At every reached public history after a draw, up to null events, continuation play is optimal for each player, since otherwise a profitable deviation on a positive-probability event would improve the initial payoff. It suffices here to test switching to one action and returning, and switching to one action and then choosing Safe forever. For a used action, the conditional future following that action has its actual equilibrium mean, and all used actions must tie. Independent private strategies do not give the players a hidden shared state. With full observation of realized actions the event of consistency with a fixed history restricts each player's private random choices separately. Equivalently work with behavioral strategies after each finite public history. Conditional on that history choices factor. Future deviations can simulate the appropriate private record conditional on the player's own chosen action. These observations also follow by first conditioning on the public draw sequence to date and applying the finite-history argument on every positive-probability action string. There are countably many finite dates, strings and required moves. Full-measure prefixes with full-measure later continuation sections suffice by integration. Induction places all reached values in every outer iterate. This establishes the Nash upper bound without any requirement on the credibility of unreached punishments.

**Finite public rules.** At exact contact in a finite rule, any requested strict-contact child must be one of its instruction values. The proof used no upper bound on the number of public random bits. Even if a finite public state is counted just before a draw with a continuum of possible prescriptions, its pre-draw payoff is fixed and there are only finitely many such values. A strict-contact child therefore still needs its exact value among them.

## 7. What the locations check

The arithmetic coding is the one in the hidden-action comparison. Its implementation here uses only realized action pairs in one unchanged table.

Take a fixed universal deterministic interpreter with three nonnegative integer counters and instructions of increment, conditional decrement, ordinary jump and halt. Input $n$ is in the first counter. Such a fixed interpreter follows from a universal tape machine. Use two counters as stacks in a fixed integer base, with nonzero digits and the top least significant. The third is scratch. Multiplication by the base and division with finite-control remainder use transfers of units into scratch and back. Push and pop therefore use the stated instructions. For input, empty the initial unary counter while pushing the input word into the second, using the third as scratch. The emptied first counter becomes the other stack. The simulated program and input are given by the unary code, with a delimiter and an effective enumeration. This is a finite compilation independent of the running time.

At an instruction encode counter contents $n_1,n_2,n_3$ and clock $t$ by the fraction
$$
                        s=2^{-n_1}3^{-n_2}5^{-n_3}7^{-t}.           \tag{18}
$$
Use a separate interval for each location. A jump requests $s/7$ in its next location. Increment of a counter with prime $p$ requests $s/(7p)$. A conditional decrement has two labels. The zero label requests $s/7$ in its specified next location and the same $s$ in a checking location excluding $p$. The positive label requires $ps\le1$, requests $ps/7$ in its next location and $ps$ in the all-primes checking location.

**Arithmetic checks.** In a checking location for a subset $S\subseteq\{2,3,5,7\}$ include a completion label at $s=1$ with no computational requests. Also include a label for each $p\in S$ with domain $0\le s\le1/p$ and request $ps$ in the same location. From $s>0$ an infinite verification is possible exactly when
$$
                         s=\prod_{p\in S}p^{-m_p}
                                  \quad(m_p\ge0\text{ integers}).
$$
Indeed each multiplication increases the fraction at least twofold until it must reach one. Conversely take out all the factors and stop. Completion still uses the row-zero return and auxiliary requests of §2. Unique factorization excludes precisely the wrong conditional branch. In particular the local numerical bound $ps\le1$ by itself would not suffice. All requested affine slopes have magnitude at most seven.

**Input and two varying cells.** Use one loading location of common reference point $c$, starting at $s=1$ with empty counters and clock zero. Its two labels have the same full interval as structural domain. One increments the first counter and requests $s/14$ in loading, the other leaves loading for the first interpreter instruction with $s/7$. Put
$$
       H_n=U_{\rm load}(2\,14^{-n}),\qquad
       z_n=1/r_*(H_n),\qquad B_*=c-1/40 .
$$
Use one extra test at each loading label, with own current contribution
$$
                  B_*+r/20\ \pm\ (1-z_n r)/100.                   \tag{19}
$$
Use plus for increment and minus for exit. At $r=r_*(x)$ the first two terms sum to $x$. The plus test permits exact contact precisely if $x\ge H_n$, the minus precisely if $x\le H_n$. After $j$ increments the local fraction is $14^{-j}$, so the inequalities force exactly $n$ increments before exit with no tie. For $j<n$ the ratio of $14^{-j}$ to $14^{-n}$ is at least 14, and for $j\ge n$ it is at most one. At input zero the guard uses the affine extension at 2, outside the promise interval. The current value is then already strictly below the threshold. The extension enters only the payment formula, with $0.49<r_*(H_n)<0.51$. Each test depends on the rational parameter $z_n$ in only the regular column-one cell. The opponent's payment there is fixed. The endpoint payments in (19) are within the asserted bounds since $1\le z_n\le3$.

**First family.** The opening requests $U_{\rm load}(1)$. Give the halt location no label. On a nonhalting run the correct requests, their finite arithmetic verifications, and all auxiliary requests form a closed collection. Section 4 implements it. Conversely exact opening forces every positive computation request by §6. An incorrect test cannot pass, and at a halt no label can deliver the required strict graph point. The first-player maximum is therefore $13/20$ on nonhalting inputs and at most $3/5$ on halting inputs. The high case is subgame perfect without public draws. The low bound applies with them even to Nash. The high threshold $5/8$ decides nonhalting and an error of $1/50$ separates the cases.

**Second family.** Give the halt location one completion label on its full interval. Opening is now always possible. If the computation halts, the correct path and its checks visit only finitely many rational requests. Each has a finite auxiliary implementation, so the joint instructions and a single absorbing Safe instruction comprise a finite equilibrium. If it runs forever, every finite prefix of the correct requests must be supported. The clock makes the positive fraction strictly smaller on every interpreter step, since the largest possible step factor is $5/7$. Different locations have disjoint intervals. Infinitely many distinct values would be needed, even allowing arbitrary lotteries on finite instructions. Thus no finite rule can use the opening. By (17) even the supremum over finite rules is at most $3/5$.

**Units.** All current contributions are between $-10000$ and $60$. Replace each stage utility $g$ by $[(1-d)g+10000]/10060$ to put the table in $[0,1]$. All incentives are unchanged up to a common positive factor. The payoff gap is at least $(1-d)/(20\cdot10060)$, so accuracy $1/600000$ in these new units is still impossible. There is a fixed number of actions, not a small bound on that number. The two variable payments concern test actions unused in the constructed high agreements. We do not need to exclude their use in every other low-payoff equilibrium.


## 8. Further consequences and exact quantifiers

**A positive sum rather than an individual objective.** In the high case the opening gives $(13/20,119/100)$ and hence $20x+y=14.19$. In the low case $x\le3/5$ and $y\le2$ by (16)–(17), so $20x+y\le14$. The same gap therefore applies to a weighted sum of the two partners' utilities, or the unweighted sum after multiplying the first person's utilities by 20. In particular the result need not rely on a passive beneficiary.

**One fixed stage table.** Omit the loading and opening labels, keeping the ordinary program, a fresh start location with one jump into the interpreter, the auxiliary labels, checks, zero and Safe. As before give halt no label. Fix this one table. Let $U_*(s)$ denote the fresh location's encoding. For input $n$ ask whether both players can attain the rational floors $Z(U_*(2^{-n}))$. The downward slope and (16) require the exact graph point. By §§4–7 the answer is yes exactly on nonhalting inputs. With the halt completion present in the second fixed table, a finite-rule answer to this same exact question is yes exactly on halting inputs. No stage data vary. The gap need not be uniform as the floors vary. This fact alone does not show that a single table's best payoff is a noncomputable real.

**Which decisions can be recognized?** For a rational game the existence of a subgame-perfect payoff weakly above rational floors has a procedure recognizing negative answers. Start with the full stage payoff box, keep every action pair's continuation variable in the previous iterate, impose the mixed best-response inequalities, and convexify only when public draws are allowed. With draws, three terms suffice in two dimensions. These are nested compact semialgebraic sets with first-order descriptions over the reals. Passing to subsequences as in §6 gives the exact payoff set at their intersection. Disjointness from a closed upper target is detected at a finite stage by compactness. Quantifier elimination decides each finite check. This gives co-recursive-enumerability, and the reduction gives completeness. Without draws public histories are just action histories. The compactness argument requires no convexification then.

For a specified bound on public memory one can test existence of a rule by the finite polynomial value and comparison equations with real variables. Enumerate deterministic next-instruction maps when public lotteries are absent. Allow stochastic matrices and an opening lottery when they are present. Thus **existence** of a finite agreement meeting the closed floors is recursively enumerable, and complete by Theorem 2. Strict comparisons of the finite supremum to a threshold are recognized from below in the same way. Existence at equality and the supremum reaching a threshold are different questions in general.

In the second family no computable bound on public instructions from the input table length can even promise an approximation to the best finite payoff at accuracy $1/50$. Otherwise on its halting instances a bounded list would pass $5/8$, and this cannot happen on the others. Directly, a successful rule must contain at least as many distinct promises as computational steps on the path of the terminating run. These conclusions concern the public instruction count, including deterministic transitions in the absence of external lottery draws.

## 9. Worked game and checks

The worked program starts with a zero test on the first counter. It stops if zero, otherwise it subtracts one and loops at a jump instruction. With a halt completion there are 193 rows and 136 columns in the sample table. This small program illustrates the compiler. These are not bounds on the size of a universal table.

The reference fractions in the two loading labels are both 1. For the zero-test branch use $1/7$ and for its multiplication-by-seven verification use $1/7$. At halt use $1/49$. The two $Q$ halves use their respective left endpoints. All remaining computational labels and the $L$ halves use midpoints. Thus the zero input follows a short rational orbit, easily checked in full. The choices are the same for all input prices.

At zero, the guard price is $4000/2001$ and loading exits immediately. At one it is $14000/6997$ and there is exactly one increment. In zero-based indexing the two changing payments are those of player 1 at $(16,9)$ and $(24,14)$. The included table for input zero has a 12-instruction public agreement with deterministic updates and opening payoffs $(13/20,119/100)$. A verifier independent of the compiler solves the discounted equations from the actual stage payments, checks both promised values and every pure unilateral change at all twelve instructions. The two cells above are unused. Reprice to input one, leaving the rule fixed. Its values on the prescribed path do not change. At instruction 2, row 24 now gains $3/699700$. This is a direct check on the direction and indexing of the guard. The proof that no other finite rule achieves high value at input one is the infinite-clock argument, not the failure of the particular 12-instruction rule.

An earlier loading threshold of $14^{-n}/2$ selected one excess increment. An independent Research Strategy reader identified that error. Formula (19) now uses the cutoff $2\cdot14^{-n}$ in local units, as verified above. Uniformity in the input and both initial cases matter separately from a reduction based only on a shifted indexing.


## 10. A separate extension to every fixed rational discount

The numerical construction above stands on its own at $1/16$. The small discount made it easy to use expanding arithmetic on positive axes. The restriction is dispensable. The following changes give a separate construction at **any specified rational** $0<d<1$, keeping two players, realized-action observation, the presence or absence of public lotteries, and variation of two cells on a fixed payoff line. The finite format may depend on the chosen discount. In this section the high value is $3/4$ and the low bound $31/100$ in the new contribution units.

### Slopes that keep the action comparison monotone

Write $\eta=1-d$. In the original construction a row's slope $s_i$ in its requested first coordinate enters through a factor $1-ds_i$. Large **negative** slopes cause no loss of monotonicity. Before assigning equal-width location intervals, split any positive-slope request $s\mapsto l s+h$ with $l>1$ into a request to its own new location at $1-(l s+h)$, followed by a request from that location at $z$ to the intended destination at $1-z$. The new location has the whole unit domain. These two slopes are $-l$ and $-1$. Their composition gives precisely the original request. This inserts a mandatory intermediate promise and preserves both arithmetic and finiteness. Ordinary computational slopes now lie in $[-7,1]$.

Choose the following constants, local to this extension,
$$
 \begin{gathered}
 A=1/4,\quad h=\eta/100,\quad T=A+h,\quad
 K=\lceil 200/\eta\rceil,\qquad m_0=\lceil 10/\eta\rceil,\\
 \lambda=1000(K+1)/\eta,\quad \omega=1/(100\lambda),\quad
       D=\eta/100,\quad \theta=\eta/10000,\\
 f(x)=2-x-h\big[(x-T)_+^2-(x-1)_+^2\big].
 \end{gathered}                                                       \tag{20}
$$
On all nonnegative amounts the graph is concave, with slope magnitude between one and $m_*=1+\eta/50$. It is affine through $T$, strictly curved between $T$ and one, and affine again beyond one. Use $m(x)=-f'(x)$. The anchor label now pays $\eta Z(A)$ in current contributions. Safe remains exactly as before.

Take equally spaced computational intervals as in §2 starting at $A+4h$, of width $\omega/(100KN)$ and with that same width as separating gap, using the new count $N$. All lie below $A+5h$. The opening is at $3/4$. Use the midpoint as reference in all labels.

### Two sources of continuation values

Place $Q$ at $A+2h$ with width $\omega/16$. Partition it into $K$ equal closed pieces. On piece $j$ the local fraction $s$ requests $1-(Ks-j)$ in $Q$, with $0\le j<K$. Thus the slope is $-K$. At a computational label or the opening, additionally request the midpoint of $Q$ minus $K(x-c)$. This stays in $Q$ by the choice of code widths. For these curved labels let each specified computational request have weight $\theta$ and use
$$
       \theta_Q=\frac{1-\sum_j\theta s_j^2}{K^2},\qquad
       \theta_L=1-\sum_j\theta-\theta_Q.
$$
At a $Q$ label the two sums are empty and its own reverse expansion is the $Q$ request. The weights are positive. Use (2) of this note with the updated derivative and the negative $Q$ slope. Then
$$
      0<s_L\le
        \frac{m_*(1+14\theta+1/K)}{1-2\theta-1/K^2}
                            <1+\eta/10 .
$$
For example use $1/K\le\eta/200$ and $0<\eta<1$ in the numerator and denominator. Positivity also follows directly since the combined magnitude of the possible positive computational terms is at most $14\theta m_*$. This gives (3) exactly with the new curvature.

For the linear part put $b=A+h/2$. Introduce intervals $J_i$ with the same left endpoint $b$ and widths $\omega(m_0+i)/(4m_0)$ for $i=0,\ldots,m_0-1$. Use the midpoint of $J_0$ as $a_L$ in the preceding paragraph. All these low requests fit $J_0$ since every $Q$ half-width in the new partition is $\omega/(32K)$ and the computational half-widths are still smaller. At $i<m_0-1$, send all of $J_i$ affinely to $J_{i+1}$. At $i=m_0-1$, send each of its two halves to $J_0$ in increasing order, using two labels. These slopes are
$$
                     s=(m_0+i+1)/(m_0+i)\le1+\eta/10 .
$$
Use weight $1/s$ for that request and $1-1/s$ for the anchor at $A$. This gives (3) on the linear portion. These are auxiliary labels only. Their overlap creates no alternative label in a computational interval.

The fixed auxiliary cycle length is $m_0$, independent of the encoded input $n$. The low path doubles its local fraction after a full cycle. The $Q$ path is an integer reverse expansion. With deterministic endpoint choices both paths from rational starts are eventually periodic. A finite set of rational auxiliary requests therefore still has a finite implementation.

### Updated prices and the upper bound

In (4) replace 20 by $\lambda$ in $b_i$, and use $r_*(x)=1/2+\lambda(x-c)$. In (6) replace the middle test by $c+(r-1/2)/\lambda$ and the last by $H+(r-r_*(H))/250$. Keep (7) and $\pi=1/2$ with the new $D,d$. Use (19) with base $c-1/(2\lambda)$ and slope $1/\lambda$ instead of $1/20$. Its varying factor is still $1-z_n r$ using the new $r_*$ and the same local cutoff $2\cdot14^{-n}$. All prices are rational. There are still just two variable cells.

Every label has radius at most $\omega$. Consequently $0.49\le r_*(x)\le0.51$ on its domain, $\rho(f(x))$ is strictly between zero and one, and the differences in (8) are at least $D-d m_*(K+1)\omega>0$. Each $s_i\le1+\eta/10<1/d$, and each $b_i$ is strictly positive and at most $\eta/1000$. Thus (5) and the two identities in (8) hold with the same argument. In particular no additional private or public draws are needed.

For the large losses choose a fixed rational $R>1$ bounding all possible nonnegative total payoffs from above. It suffices to take one plus the maximum of zero and all nonnegative current contributions before the mismatch penalties are inserted, divided by $\eta$. For the two varying tests take the maximum at parameter endpoints 1 and 3. Let $M_0=100R$, $J=10R$. The probability isolation proof applies, since the opposing cases give at most $-90R$ immediately. In (10), bound $e_i,e$ by $R\gamma/(1-\gamma),R\alpha/(1-\alpha)$ respectively. The estimates on the graph hold on the entire possible range of the auxiliary $X$, even if $X>1$.

Now the upper-domain guard gives $r\le r_*(\bar x)+250\Delta$, hence $d(u_i-x_i(\bar x))\ge(1-\eta/4)\Delta-d e_i$. The new version of (15) is
$$
 Y-f(X)\le E-
   \left(\frac{1-\eta/4}{d}-m_*\right)\Delta
       + m_*R\frac{\gamma}{1-\gamma}+R\frac{\alpha}{1-\alpha}.
$$
The subtracted coefficient is strictly positive since $d m_*<1-\eta/4$. The penalties strictly absorb these errors and so do the special tests at the opening. The anchor's regular amounts are now $\eta Z(A)$, for which the anchor estimate uses concavity at $A$ in place of zero. In a positive-excess equality, a curved label must lead into the affine region. Every maximizing label in that region is an auxiliary label with first coordinate strictly greater than $A$. A low request for the anchor has mean $A$ and would have to use only such maximizing labels, impossible. This eliminates positive excess.

For exact contact an additional point matters at high discounts. The numerical bound $X\le 2d$ in the original construction no longer separates the anchor from the code intervals. At anchor contact the penalties first force regular play. The resulting parent is $(1-d)Z(A)+d\,(u,v)$ with $v\le f(u)$. At any first coordinate strictly between $T$ and one the supporting line strictly exceeds $f(A)$ at $A$. The anchor's positive current weight therefore makes contact there impossible. Every code, $Q$ and opening request lies strictly inside that curved part. Hence all the required contact implications of §6 remain valid. This point was flagged in the independent read of the discount extension.

At each nonopening regular row its current contribution conditional on regular columns is at most
$$
        (A+5h)-d A+\eta/2000<0.31\eta.
$$
This includes the low labels because their children are no lower than $A$. The anchor and Safe also obey this upper bound. At the opening the value is forced to $3/4$. Taking a supremum over instructions with or without an opening gives the upper bound $3/4$ in general and $0.31$ if the opening cannot occur. This proves both impossibility conclusions at the specified $d$. The common upper bound on stage payments and the fixed accuracy after rescaling can depend on $d$. The construction permits larger action sets when the discount gets close to one. It makes no statement about one fixed game as its discount varies.


## 11. Which computational question does this address?

[Abreu and Sannikov](https://www.princeton.edu/~dabreu/index_files/algorithm24Apr2012-2.pdf#page=1) obtain a finite extreme-point bound for two players with perfect monitoring, public randomization and pure actions after the draw. This paper changes what the parties can do at a given public instruction. Each can randomize independently, with the resulting actions observed in full. A change in the probability distribution itself is not separately reported.

[Berg and Schoenmakers, sections 1 and 6](https://www.mdpi.com/2073-4336/8/4/47) discuss computing all equilibria in the mixed setting without public correlation and take the punishment values as given. Here even the numerical frontier cannot be certified across the class, despite an explicit stationary profile giving all punishment minima. [Berg's analysis of two-by-two games](https://acris.aalto.fi/ws/portalfiles/portal/30566868/SCI_Berg_Set_valued_games_preprint_compmixed.pdf#page=27) describes limitations of its outer procedure. Our finite menus do not settle that smaller class.

[Ummels and Wojtczak](https://arxiv.org/pdf/1109.4017#page=32) obtain undecidability in stochastic multiplayer games with winning objectives. The present game has neither a state transition nor a terminal winning event. [Burkov and Chaib-draa](https://arxiv.org/pdf/1002.1718#page=15) address approximate incentive constraints. The value of an exact agreement can be separated by a fixed amount even though small changes in incentives are decisive. The finite upper checks here use [real quantifier elimination](https://projects.csail.mit.edu/jacm/References/basupr1996%3A1002.html), and the interpreter can use the usual [two-stack simulation](https://jeffe.cs.illinois.edu/teaching/algorithms/models/08-universal.pdf#page=4). These comparisons motivate the question and describe the boundary. They do not constitute an exhaustive priority claim.

The paper in this branch with many players and two choices apiece also constructs a single game with noncomputable extreme values. That last result has no two-player implication here. The earlier two-player construction with hidden actions uses explicit public signals. It supplied the arithmetic encoding and the use of a curved boundary. Its signal-dependent tests cannot be applied under full observation. The two independent probability constraints in §§3–5 replace them.

The calculations in this package address different possible errors. The table builder checks endpoints, polynomial identities and the guard. The verifier reads a complete stage table with no compiler imports and checks its exact strategy. The formal files prove supporting-line identities, the probability caps and their saturation, the bound in (15), the consequences of a maximum excess, the opening exclusion and the corrected input index. The derivation of the equilibrium envelope from the strategic game, the simulation of the universal interpreter and the global impossibility conclusions use the written proofs.


## 12. One fixed rational game whose best agreement cannot be played algorithmically

The family result concerns estimating values. There is also a fixed-table distinction between **knowing the value** and **implementing the agreement**.

**Theorem 4.** One two-person rational table at discount $1/16$ has maximum first payoff exactly $13/20$, attained without any common randomizer. Yet in every Nash equilibrium giving the first player more than $3/5$, even with public lotteries, the set of finite positive-probability **row strings alone** is not computably enumerable. In particular no exact high equilibrium has a uniformly computable distribution of realized actions. In any exact Nash equilibrium implemented by two strategies that generate their actions by algorithms reading independent or common fair bits and finish each decision almost surely, player 1's payoff therefore cannot exceed $3/5$. Each finite-horizon distribution in a particular high equilibrium can nevertheless have only rational entries.

**Proof.** Fix an effective numbering of all ordinary programs with natural input and a bit output when defined. Test a binary word $v$ of length $k$ as follows. For each $i<k$, run program $i$ on input $i$ for $k$ steps. If it returns a bit require the $i$th bit of $v$ to be its opposite, indexing bits from zero. The accepted words form a decidable prefix-closed tree. An infinite branch exists by choosing the opposite whenever the computation eventually produces a bit, and choosing arbitrarily otherwise. There is no computable infinite branch. A program computing the bits of such a branch would be contradicted at its own index.

Use a fixed tape machine that repeatedly chooses the next bit nondeterministically and performs this bounded test of the whole prefix. On rejection it halts. The two-stack compilation of §7 applies. At a binary choice instruction use two distinct ordinary jump labels with distinct action names, one for each bit. Every bit append and ensuing bounded test finishes in finitely many machine steps. Use the first family, omitting the halt label, with a fixed zero input. An infinite accepted branch gives the closed collection of requests needed in §4 and thus the high payoff. All local probabilities of this witness are rational. Every finite horizon has finitely many histories, so its finite-dimensional probabilities are rational too, with no assertion of a uniform algorithm returning them.

In any Nash equilibrium above $3/5$ the opening occurs with positive probability at the initial draw by (17). Its row requesting loading has positive probability and can belong to no other label. Conditional on observing that row the next computational promise must be exact. This conclusion is independent of the realized regular column. Induct on positive-probability prefixes in which the first row requests loading and each later row requests the **next program step**, skipping self-repetitions, arithmetic checks and auxiliary branches. At every such prefix some next-step row has positive conditional probability, since every permitted label must put positive weight on that request. Observing any such row reveals its label and hence the new encoded location and counters. The strict-contact argument applies conditionally at every reached history with that row prefix. Public lotteries may select different admissible labels, but do not allow a false computation. Different labels have disjoint row names.

If the support of finite row strings were computably enumerable, begin with the specified loading request. At each step enumerate until finding a positive one-row extension using a next-step row of an admissible label at the known location. This search terminates at every step. Follow the first such extension, keeping the row string, and output the bits of successive choice instructions. The effective computation obtained in this way cannot halt. It outputs arbitrarily many bits because each bounded test terminates. This is a computable infinite accepted branch, a contradiction.

Uniformly computable prefix probabilities have enumerable positive support, by enumerating rational lower certificates of strict positivity. Also a fair-bit procedure generating each finite play prefix almost surely has enumerable positive support. Every finite terminating computation reads finitely many bits and is witnessed by finite bit strings. Enumerate those finite runs. A prefix of positive probability includes such a run and each such finite witness has positive probability. This proves the claim. The players are not assumed to know or inspect the other's random bits.

[Dargaj and Simonsen's abstract](https://researchprofiles.ku.dk/en/publications/discounted-repeated-games-having-computable-strategies-with-no-co/) concerns a computable strategy in a subgame-perfect equilibrium with no computable best response. Here a **payoff floor** precludes an enumerable observed support under *every* equilibrium that clears it, irrespective of who plays which strategy. The negative statement is deliberately about uniform computation across all finite strings. The game still has the computable Safe equilibrium. In a different equilibrium concept that forbids noncomputable deviations, the argument would require additional analysis.
