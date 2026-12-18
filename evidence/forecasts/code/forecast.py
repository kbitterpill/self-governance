"""Apply the sufficient two-choice tests to exact positive-price records.

Pass numbers as fractions, decimals or strings. No estimation of preferences
or of rates takes place. Payoffs and balances use quantities of the one good.
"""
from fractions import Fraction as F

def number(x):
    return F(str(x))

def account(x, y, t, r, R):
    """x, y are purchases. t is the next balance after y, including interest.
    Gross return r applies only before y. Gross return R applies thereafter.
    """
    x,y,t,r,R=map(number,(x,y,t,r,R))
    if not (x>0 and y>x and 0<=t<y and 1<r<=R):
        raise ValueError("This routine assumes 0<x<y, 0<=t<y and 1<r<=R.")
    p=1/r
    q=1/R
    z=y+q*t
    g=z-x
    alpha=(p-q)/(1-q)
    basic=R*alpha*g/(1+alpha)
    strong=basic
    if r>=R*(R-1) and x-(r-1)*g>=t:
        h=(R-r)/(R-1)
        strong=R*h*g/(1+h)
    linear=min(x/5,g/(8+q))
    charge=max(basic,strong,linear)
    return {
        "cash_at_first_date": x+p*z,
        "cash_at_second_date": z,
        "passes_basic_affordability_test": x>=(1-q)*z and (p==q or x>(1-q)*z),
        "price_only_forecast_strictly_above": basic,
        "with_longer_transfer_strictly_above": strong,
        "finite_commitment_forecast_strictly_above": max(linear,strong),
        "must_err_by_price_comparison": strong>=t,
        "must_err_if_finite_commitments": charge>=t,
        "after_ban_first_purchase_at_least": max((x+p*z)/(1+p),min(y,x+p*(z-t))),
        "fixed_transfer_compensation_at_least": (p-q)*min((y-x)/p,z-t),
    }

def unrestricted_cutoff(x, y, R):
    """Theorem in Appendix A.  Equal gross returns only.
    If x<y and the after-interest balance is at most this cutoff, a forecast
    error is required without any growth assumption. A larger value is silent.
    """
    x,y,R=map(number,(x,y,R))
    if not 0<x<y or R<=1:
        raise ValueError("Need 0<x<y and R>1.")
    j=y-x
    lam=min(j,(R-1)*y)/2
    return min(j/4,(1-1/R)*y/4,R**2*j*lam/(64*y))

def root_bracket(x,z,R,tolerance="1e-8"):
    """Bound the implicit forecast cutoff by rational bisection.
    z is entering wealth at date two, not the observed second purchase.
    """
    x,z,R,tolerance=map(number,(x,z,R,tolerance))
    if not 0<x<z or R<=1 or tolerance<=0:
        raise ValueError("Need 0<x<z, R>1 and a positive tolerance.")
    lo=F(0)
    hi=(z-x)*R
    while hi-lo>tolerance:
        m=(lo+hi)/2
        if m<unrestricted_cutoff(x,z-m/R,R):
            lo=m
        else:
            hi=m
    return lo,hi

if __name__=="__main__":
    for r in ["1.02","1.04"]:
        print(f"First gross return {r}, then 1.04")
        for label,v in account(104,153,"1.04",r,"1.04").items():
            print("  ",label,v)
    print("Constant 4% without the growth condition. A sufficient cutoff is",
          unrestricted_cutoff(104,153,"1.04"))
    print("First-purchase forecast cutoff bracket at 4%",
          tuple(map(float,root_bracket(104,154,"1.04"))))

