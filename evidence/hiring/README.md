# The Value of Information in Competitive Hiring

[Paper](../../papers/hiring.pdf) · [LaTeX source](hiring.tex) · [Interactive example](https://kbitterpill.github.io/self-governance/#hiring)

In [Bei and Zhang’s competitive secretary model](https://personal.ntu.edu.sg/xhbei/papers/secretary_aaai22.pdf#page=7), the employers agree on who ranks first. Each applicant interviews with different employers at independently drawn times. A hire of anyone other than the best candidate removes that employer from competition. The adaptive policy observes exits.

With ten employers, the probability that nobody hires the best candidate falls from **8.46% to 6.43%**. This is the largest absolute improvement across market sizes. In the large-market limit, the relative reduction approaches **68.7%**. The underlying probability is asymptotic to 1/k without news and C/k with news, where 0.3126832553 ≤ C ≤ 0.3128364822.

### Replay the numerical bounds

The [trace](trace.big) contains the lower and upper endpoints used to enclose the adaptive inverse cutoffs, scaled by 2^58. To check the stored trace with the standard Python library, run

~~~sh
python3 -IBS small.py
python3 -IBS extremes.py
python3 -IBS tail.py < trace.big
python3 -IBS independent_tail.py < trace.big
~~~

[small.py](small.py) computes the first three roots separately and tabulates selected market sizes. [extremes.py](extremes.py) brackets the markets with the largest gains. [tail.py](tail.py) and [independent_tail.py](independent_tail.py) enclose the limiting constant using different implementations. The [independent calculation](independent-tail.txt) uses 104-bit directed integer arithmetic. The [independent calculation](independent-tail.txt) uses 104-bit directed integer arithmetic. The [reference output](check.txt) gives the interval through 16,384 employers.

Regenerate the trace using a C++17 compiler with signed 128-bit integers.

~~~sh
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all bounds.cpp -o bounds
./bounds 16384 > replay
cmp replay trace.big
~~~

The equilibrium and limiting arguments are in the paper. The calculation uses the bounds proved there.

Build from this directory with `tectonic --untrusted hiring.tex`.
