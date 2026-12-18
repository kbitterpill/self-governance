# Equilibrium Payoffs and Memory in the Repeated Prisoner’s Dilemma

[Paper](../../papers/dilemma.pdf) · [LaTeX source](dilemma.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#dilemma)

The table pays (3,3), (5,0), (0,5) and (1,1). Each round begins with a public draw, followed by independent private choices. Everyone sees the realized actions. The paper characterizes all subgame-perfect equilibrium payoffs for this table and calculates the smallest number of public instructions that support the best equal payoff.

An instruction specifies both players’ action probabilities and the distribution of next instructions after each outcome. The count includes punishments. The opening draw is free.

### Reproduce the memory counts

~~~sh
python3 -B check_thresholds.py
python3 -B check_example.py
python3 -B check_core.py
~~~

The first script uses rational intervals to locate the critical discount between 0.49868869591341 and 0.49868869591342. It verifies the counts of 93 and 217 just below that point. The second checks unilateral incentives at every instruction in the four-instruction agreement at 0.48, which gives each player 2.82. Both use the standard library.

The last command requires SymPy and checks the polynomial identities and signs used in the proof. Sections 1–8 derive the payoff frontier. [Section 9](../../papers/dilemma.pdf#page=13) uses it to prove the exact minimum number of instructions.

The included vector figures can be regenerated with `python3 figures.py` using ReportLab.

Build the manuscript with `tectonic --untrusted dilemma.tex` from this folder.
