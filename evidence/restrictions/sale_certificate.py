"""A price certificate for Section 3, When can buying a restriction hurt?
Run with no arguments for the example, or supply a CSV with header
name,F_low,F_high,A_low,A_high
F = forecast saving and A = actual mean saving from full commitment.
An exact value has equal endpoints. Decimal and fractional inputs work.
The same informed state, stable menus and mixture assumptions must hold.
The program is a calculation. It makes no changes to anyone's options.
"""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction as F
from pathlib import Path
import json

def example():
    return [("Diversion","3.75","4.25","3.75","4.25"),
            ("Substitute","2.25","2.75","9.75","10.25")]

def checked(rows):
    names=set()
    for r in rows:
        if len(r)!=5:raise ValueError("Each row requires a name and four values")
        k,a,b,c,d=r
        if not isinstance(k,str) or not k.strip() or k in names:
            raise ValueError("Use distinct, nonempty menu names")
        a,b,c,d=[F(str(x)) for x in (a,b,c,d)]
        if not (0<=a<=b and 0<=c<=d):raise ValueError("Invalid lower or upper bound for "+k)
        names.add(k)
        yield k,a,b,c,d

def certificate(rows,fee=None):
    data=list(checked(rows))
    if not data:raise ValueError("Please supply a nonempty list of menus")
    score=F(0)
    plan=None
    for i,fl,fh,al,ah in data:
        gap=(fl-ah)/2
        if gap>score:
            score=gap
            plan=(i,None,F(1),fl,ah)
        for j,gl,gh,bl,bh in data:
            if i==j:continue
            den=fl+ah+gh+bl
            if not den:continue
            gap=(fl*bl-gh*ah)/den
            if gap>score:
                score=gap
                w=(gh+bl)/den
                plan=(i,j,w,w*fl-(1-w)*gh,w*ah-(1-w)*bl)
    # Independent intersection certificate at the claimed minimum.
    lo=max([F(0)]+[(l-score)/(l+b) for _,l,_,_,b in data if l+b])
    hi=min([F(1,2)]+[(h+score)/(h+a) for _,_,h,a,_ in data if h+a])
    if lo>hi:raise ArithmeticError("Infeasible interval certificate")
    result={"D_box":score,"best_fraction_lower":lo/(1-lo),"best_fraction_upper":hi/(1-hi)}
    if plan is None:
        result["decision"]="The record does not certify a confident mistake."
        return result
    i,j,w,F0,A0=plan
    p=F(str(fee)) if fee is not None else ((F0+A0)/2 if j is None else score/2)
    if p<=0:raise ValueError("The proposed fee must be strictly positive")
    if j is not None and (F0!=score or A0!=-score):
        raise ArithmeticError("Wrong mixture")
    result.update(positive_menu=i,negative_menu=j,positive_weight=w,negative_weight=1-w,
                  proposed_fee=p,forecast_net_at_least=F0-p,actual_net_at_most=A0-p,
                  both_margins_at_least=min(F0-p,p-A0))
    if F0>p>A0:
        result["decision"]="This sale has a positive forecast gain and a negative actual gain throughout the intervals."
    else:
        result["decision"]="This fee does not certify both strict margins for the selected offer."
    return result

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path,nargs="?")
    p.add_argument("--fee",help="Check this positive fee on the selected offer")
    args=p.parse_args()
    if args.table:
        with args.table.open(encoding="utf-8-sig",newline="") as fh:
            r=DictReader(fh)
            keys=["name","F_low","F_high","A_low","A_high"]
            if r.fieldnames!=keys:raise ValueError("Expected header "+",".join(keys))
            rows=[tuple(row[key] for key in keys) for row in r]
    else:rows=example()
    print(json.dumps(certificate(rows,args.fee),indent=2,default=str))
if __name__=="__main__":main()
