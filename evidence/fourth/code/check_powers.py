"""Rational exponent margins. For u=1/k in (0,1/4], check both endpoints.

Each quantity tested is affine. The estimates are for fixed k.
These checks do not give uniform asymptotics in k.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions.")

def q(y):
    return Q(str(y))

def affine(name,c,d=0):
    c,d=q(c),q(d)
    assert c>=0 and c+d/4>0,(name,c,d)
    print(name,"constant",c,"at k=4",c+d/4)

b=q('.627');r=1-b
affine('time discretization',2*b-1,-1)
affine('terminal transition area','.369',-1)
affine('mask fits before terminal',q('.370'),-q('.936'))
affine('mask area',0,q('.936')+q('.48')-1)
affine('mask dominates nonlinear error',0,1-q('.48'))
# 2−sigma(k−1)−(1+1/k) = (1−.936)(1−1/k)
affine('off-mask error',1-q('.936'),q('.936')-1)
# k≥4 gives max(2,k/2)=k/2
affine('sign-pair coverage',q('.366')-q('.720')/2)
affine('slope-control upper band',q('.272')-q('.270'))
affine('slope-control lower band',0,q('.270')-q('.268'))
affine('slope-control area',0,2*q('.368')+q('.267')-1)
affine('terminal sign',0,2*q('.368')-q('.72'))
affine('small-q area',0,q('.368')+q('.72')-1)
affine('narrowed value width exponent',0,q('1.005')-q('1.003'))
assert q('1.005')-q('.720')==q('.285')
affine('inner hull scale',0,q('.368')-q('.285'))
affine('second derivative comparison',0,2*q('.285')-q('.368'))
affine('tiny-q derivative',r-q('.368'))
affine('small-q derivative',r-q('.285'),-q('.285'))
affine('baseline derivative',r-q('.371'))
affine('slope derivative',r-q('.273'),-q('.368'))
affine('value derivative',r,-(2*q('1.005')-q('.720')))
affine('early kth reading below cutoff',q('.369')-q('.23'))
affine('all its children reach terminal region',2*q('.20')-q('.371'))
affine('late kth reaches the plateau',q('.48')-q('.371'))
affine('late kth stays outside the spike',1-q('.55'))
affine('both positions precede mask',0,q('.936')-q('.55'))
affine('prefix perturbation',1-q('.23'),q('.23')-1)
print('All checks passed.')
