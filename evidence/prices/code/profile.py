"""Independent checks of the staircase law and convergence on finite grade grids.
Run with numpy, scipy and mpmath. The LP does not assume the renewal or shift ansatz.
"""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from verify_inventory_coefficient import renewal,coefficient
from pathlib import Path
def grid(q,m):
    """Minimize the maximum lost area over distributions of arbitrary q cutoffs.
    Equivalent dual expressed as maximizing full area minus best list score.
    A compact LP keeps each prefix endpoint score as a free upper bound.
    """
    # theta[1..m] (m), states for depth 1..q at endpoints 1..m (m q), best score.
    rows=[]; cols=[]; data=[]; rhs=[]
    def add(terms):
        for col,x in terms:
            rows.append(len(rhs));cols.append(col);data.append(x)
        rhs.append(0.)
    for j in range(1,m):add([(j,1),(j-1,-1)])
    for d in range(1,q+1):
        for j in range(1,m+1):
            for i in (range(j) if d>1 else [0]):
                add([(d*m+j-1,-1),(j-1,(j-i)/m)]+([((d-1)*m+i-1,1)] if i else []))
    O=(q+1)*m
    for j in range(1,m+1):add([(q*m+j-1,1),(O,-1)])
    A=coo_matrix((data,(rows,cols)),shape=(len(rhs),O+1)).tocsr()
    r=linprog(np.r_[-np.ones(m)/m,np.zeros(q*m),1.],A_ub=A,b_ub=rhs,bounds=(0,1),method="highs")
    assert r.success
    return -r.fun, r.x[:m]
def best(theta,q):
    # Enumerate all possible preceding endpoints without using the LP variables.
    v=np.r_[0.,np.asarray(theta)];m=len(theta)
    dp=np.zeros(m+1)
    for _ in range(q):
        dp=np.array([np.max(dp[:j+1]+v[j]*(j-np.arange(j+1))/m) for j in range(m+1)])
    return dp.max()
def worst_profile(q,x):
    # The square graph is self inverse between the two flat edges.
    R=1/renewal(q)
    from scipy.optimize import brentq
    f=lambda t:float(R*renewal(t))
    if x<=R:return 1.
    return f(max(0,q-brentq(lambda t:f(t)-x,0,q)))
def validate():
    table=(Path(__file__).resolve().parents[1]/"sections"/"start.tex").read_text()
    for L in [1,2,3,4,5,10]:
        R=1/renewal(L-1)
        M=sum(coefficient(L-1,False))
        row=f'{L}&{float(100/(1+R)):.4f}\\%&{float(1+R):.6f}&{float(M):.6f}'.replace('&0.','&.')
        assert row in table,row
    for q in [1,2,3,4,5]:
        R=float(1/renewal(q))
        for n in [20,60,100]:
            loss,theta=grid(q,n)
            assert abs(loss-theta.mean()+best(theta,q))<1e-6
            assert R-1/n-1.e-7<=loss<=R+1.e-7
            prediction=np.array([worst_profile(q,j/n) for j in range(1,n+1)])
            assert prediction.mean()-best(prediction,q)<=loss+1e-7
            print(f'q={q} grid={n:3d} LP={loss:.7f} continuum={R:.7f} distance={np.mean(abs(prediction-theta)):.6f}')
    print('Rounded price table, grid bounds and independent list calculation agree.')
if __name__=="__main__":validate()
