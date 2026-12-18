# Computing Optimal Equilibrium Payoffs in Two-Player Repeated Games

Source and verification package. It contains a complete table for the worked example and a verifier that needs no compiler or mathematical packages. The manuscript starts from the 1/16 case. The longer note gives the exact formulas with additional proof details. Numbered sections in the note follow the order of derivation.

## What the theorem says

Two simultaneous players mix independently, then observe the actual action pair in full. At a fixed discount there is no uniform algorithm that estimates even one player's best exact subgame-perfect payoff to the accuracy in Theorem 1. The construction needs no public lottery, and adding one is harmless even to the Nash upper bound. Both worst punishments and a common profile delivering them are given. No claim is made about two actions each. The fixed action counts of the universal construction can be large.

[Manuscript](../../papers/games.pdf) · [Detailed derivation](derivation.md)

## First reproduce the example

Use standard Python 3.11 or newer. Keep assertion checks enabled. No dependencies, network or system-specific paths are needed.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -IBS checks/verify_game.py
python3 -IBS checks/compile_game.py --export regenerated.json
cmp regenerated.json checks/two-people.json
python3 -IBS checks/any_discount.py
~~~

The verifier reads only two-people.json and the Python standard library. It constructs the actual transition matrix, recomputes both values by rational elimination and checks every action of each player at every instruction. Thus it can be run independently of the compiler. It then changes only the two variable payments. The path still has the same values but the loading action is no longer optimal.

In checks/two-people.json, stage is the complete 193 by 136 array. Each element contains two rational strings giving actual stage utilities. Indices start at zero. The compiler itself works first in current contributions, multiplying stage utility by 15/16. The discount entry is 1/16. The roles field is descriptive. The public instruction list starts at index 1, with Safe at 0. At each instruction the row and column dictionaries give independent probability distributions using action indices as keys. On a pair in their product support use regular_next_by_row to obtain the next public instruction. Any pair outside that support leads to Safe. Values are recorded for comparison with the independent recomputation. The replacement triples give row, column and the new stage utility of player 1 for input one.

This example uses a test followed by a possible unending loop. Input zero exits loading at once and completes. Input one loads the first counter once and then runs forever. The 12-instruction machine belongs to input zero in the completion family. Its clean payoff pair is (13/20,119/100). The gain at the repriced row is 3/699700. The two prices are 4000/2001 and 14000/6997. In a prior draft the threshold loaded one extra unit. The test and proof use twice 14 to the power minus n, including an extrapolated price for n=0.

## Construction and its checks

Game in compile_game.py accepts a finite sequence of counter instructions. The available forms are ('jump', target), ('inc', prime, target), and ('test', prime, zero_target, positive_target). The primes 2, 3 and 5 name the three counters. Targets are zero-based program locations or 'halt'. A positive test simultaneously decrements. The control represented by 'halt' has no label in the first family and a completion label in the second. A fixed universal tape program can be translated into these instructions by the construction on page 13. The sample is not a universal interpreter. The finite instruction generator has a size guard for testing. Exceeding it supplies no evidence of nonexistence. The theoretical reduction does not run the input program to compute the game.

The special center choices in the worked example shorten its rational auxiliary paths. They are fixed across input numbers. Setting compact=False uses midpoints on the ordinary computational labels. The two-cell guard still works then. Any-discount arithmetic and size estimates are separate from the small sample. The discount checker evaluates the general bounds at selected rational inputs, not a universal interpreter table at each discount.

## What the formal checker covers

PathDraw and PureLottery prove elementary finite-lottery facts. Contact proves the upper-curve geometry and Jensen contact implications. BlockPricing checks the regular payment identities, caps and saturation. BudgetEnvelope proves the displacement bound, the aggregate estimate with test mass, the maximum-excess exclusion of extraneous actions and the special opening exclusion. Guard checks the loading decision for every natural n and step j, along with the low-payoff estimate and rescaling. Closure checks conditional mean and maximum-propagation steps.

These lemmas do not constitute an end-to-end machine proof. In particular the equilibrium representation, finite-action compiler as a whole, the universal-machine simulation, the program-tree application, and the arbitrary-discount theorem are written arguments. The worked-game verifier is a reproducible example, not a test of the halting alternative for arbitrary programs.

## Formal scope and rebuilding the paper

Lean 4.33.0 and the exact mathlib revision appear in lean/lean-toolchain and lean/lakefile.toml. Set LIB_ROOT to the parent directory of a prebuilt mathlib and its sibling dependencies. The supplied verification script uses a fresh temporary directory, treats warnings as errors, runs the kernel checker and requires no network. For a fresh environment first prepare dependencies in the lean folder with lake update and lake exe cache get.

~~~sh
LIB_ROOT=/path/to/project/.lake/packages FULL_REPLAY=1 sh lean/verify.sh
~~~

The figure sources are in graphics.py. The supplied PDFs are ready to use. Compile games.tex in this directory with Tectonic.
