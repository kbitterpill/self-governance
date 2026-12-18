# How Many Times Can Saving Disappear?

[Paper](../../papers/ranges.pdf) · [LaTeX](ranges.tex) · [Original question, p. 1895](https://debrajray.com/wp-content/uploads/2017/12/BernheimRayYeltekin2.pdf#page=19)

[Theorem 1](../../papers/ranges.pdf#page=2) gives an economy for any prescribed number of separate saving ranges. At a balance in one of these ranges, some equilibrium permits an increase in assets. At the intervening balances constructed in the proof, every equilibrium requires a decline. The result allows history-dependent plans and public randomization.

The written proof uses a quadratic maximization problem in §2, a declining equilibrium in §3, bounds on all equilibrium continuations in §4 and a limiting argument in §5. The [appendix](../../papers/ranges.pdf#page=12) gives a separate, fully specified economy.

## Ten ranges

Run the following from this directory with Python 3.11 or later.

~~~sh
python3 -IBS ten_ranges.py
~~~

[The checker](ten_ranges.py) uses integer bounds on roots and arithmetic. It verifies the candidate switch locations in [switches.txt](switches.txt) and bounds the advantage of a withdrawal at 21 increasing initial balances. The [recorded output](ten-ranges.txt) alternates between 11 points of forced decline and 10 points at which saving is possible. The appendix extends these strict inequalities to open intervals.

## Independent calculations

~~~sh
python3 -BS lemma_checks.py 200
python3 -BS ten_independent.py
~~~

[lemma_checks.py](lemma_checks.py) uses [iterate.py](iterate.py) to test the oscillation argument numerically. [ten_independent.py](ten_independent.py) uses [economy.py](economy.py) to recompute the declining policy from the choice problem at 480-digit precision. It checks the center and both endpoints of each test interval. These scripts use the Python standard library. The second takes several minutes.

## Build the paper

Run `tectonic --untrusted ranges.tex` with [regions.pdf](regions.pdf) in the same directory. To redraw the figure, run `python3 -B figure.py` with ReportLab installed.
