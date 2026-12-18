"""Compute the exact-formula guarantee at each price count in the reader."""
from decimal import Decimal as D, localcontext
from math import factorial
from pathlib import Path

with localcontext() as ctx:
    ctx.prec=70
    table=(Path(__file__).resolve().parents[1]/'sections/start.tex').read_text()
    for prices in range(1,11):
        x=prices-1
        visits=sum(D((-1)**j*(x-j)**j)*D(x-j).exp()/factorial(j) for j in range(x+1))
        percent=100*visits/(1+visits)
        if prices in (1,2,3,4,5,10):
            assert f'{prices}&{percent:.4f}\\%' in table
        print(f'{prices:2}  {percent:.4f}%')

