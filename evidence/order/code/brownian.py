"""Integer proof of the Brownian control bounds. Uses Python 3.11+ and C++20."""
from fractions import Fraction as F
from math import isqrt,factorial
from functools import lru_cache
import subprocess,sys,pathlib,os
L,S,B=1<<37,1<<50,1<<34
scale=10**64
def atan(q):
    lo=hi=0
    for j in range(60):
        # first omitted term is positive
        num=(-1)**j*scale
        den=(2*j+1)*q**(2*j+1)
        lo+=num//den;hi-=(-num)//den
    assert 121*q**121>scale
    return lo,hi+1
def normal():
    # Machin bounds and inverse square root
    a,b=atan(5);c,d=atan(239)
    l=16*a-4*d;h=16*b-4*c
    return isqrt(scale**3//(2*h)),1+isqrt(scale**3//(2*l))
L0,U0=normal()
# phi(8) < 6e-15, hence the same for the one-sided tail by Mills' bound.
assert F(U0,scale)<F(6,10**15)*sum(F(32**m,factorial(m)) for m in range(90))
@lru_cache(None)
def call(j,d):
    # encloses E[(N-j/d)_+] in integer units 10^(-64)
    assert 0<=j<=9*d
    lo=hi=b=c=scale
    for t in range(1,242):
        den=2*t*d*d
        b=b*j*j//den;c=(c*j*j+den-1)//den
        if t&1:lo+=b//(2*t-1);hi-=(-c)//(2*t-1)
        else:lo+=(-c)//(2*t-1);hi-=b//(2*t-1)
    # alternating remainder in the 241st term's magnitude
    lo-=(c+482)//483
    assert lo>0
    return lo*L0//scale+(-j*scale)//(2*d),-((-hi)*U0//scale)-j*scale//(2*d)
def prepare(M,d,R,slopes):
    J=len(slopes);s=d*isqrt(M);K=8*s
    assert s*s==d*d*M
    assert 0<=slopes[0] and slopes==sorted(slopes) and slopes[-1]<=B//2
    weights=[0]
    for j in range(1,K+1):
        a,b=call(j-1,s);c,e=call(j,s);f,g=call(j+1,s)
        w=(a+f-2*e)*s*L//scale
        w=max(w,0)
        assert (w+2)*scale>=(b+g-2*c)*s*L
        weights.append(w)
    weights[0]=L-2*sum(weights)
    assert weights[0]>=0
    return ' '.join(map(str,[M,d,R,J,K,50,37,34]+weights+slopes))+'\n'
def show(M,d,R,slopes,text):
    words=list(map(int,text.split()))
    J=len(slopes);s=d*isqrt(M);K=8*s
    assert len(words)==4+J
    val,mass,first=words[:3];hist=words[3:]
    assert 0<=mass<=S and sum(hist)<=M*S and min(hist)>=0
    phi=(sum(2*w*(call(j,d)[1]-call(j+1,d)[0]) for j,w in enumerate(slopes))+B*call(J,d)[1])
    tau=F(J,2)-F(sum(slopes),B)
    lo=F(val,M*d*B)-F(phi,scale*B)-tau/(M*d)-F(1,20*s*d)
    # tail action bound by occupancy deficit, maximum call gap on mesh 1/(100*d)
    dt=100*d
    delta=F(0)
    for l in range(J*100+1):
        approx=sum(v*max(0,100*i-l) for i,v in enumerate(hist))+(M*S-sum(hist))*(100*J-l)
        delta=max(delta,F(approx,2*M*S*dt)-F(call(l,dt)[0],scale))
    delta+=F(1,20*dt*dt)
    drop=F(S-mass,2*S)*F(R+J+K+M*J+2*M*d,M*d)
    noise=F(1,2*d)*(F(2*K*(K+1),L)+F(12*(s+1),10**15))
    high=F(first,S*M*d)+delta+drop+noise
    # These floating-point displays have no role in the certificate.
    print('timing lower, interpolation',float(tau/(M*d)),float(F(1,20*s*d)))
    print('terminal cost, correction, pruned, noise',float(F(first,S*M*d)),float(delta),float(drop),float(noise))
    print('bounds',float(lo),float(high),flush=True)
    assert F(first,S*M*d)<F(156911,10**6)
    assert delta<F(32,10**6) and drop<F(1,10**6) and noise<F(14,10**6)
    return lo,high

SOURCE=r'''// Exact grid dynamic program. C++20 with unsigned __int128.
// All arrays use integers. Rounded values are always rounded downward.
#include <algorithm>
#include <cstdlib>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;
using u128 = unsigned __int128;
using vl = vector<u64>;
int M, d, R, J, K, nfft;
constexpr unsigned lgL=37, lgS=50, lgF=34;
constexpr u64 S=1ULL<<lgS, F=1ULL<<lgF, L=1ULL<<lgL;
constexpr u32 A=998244353, B=1004535809, C=469762049;
constexpr u128 Q=u128(A)*B*C;
template<u32 P> u32 modexp(u32 a, u32 n){
    u64 b=a,r=1;
    while(n){if(n&1)r=r*b%P; b=b*b%P; n>>=1;}
    return u32(r);
}
// Primes below 2^30, all congruent to one modulo 2^21, with primitive root 3.
template<u32 P> struct Transform{
    vector<u32> w,kernel,f;
    static inline u32 mul(u32 a,u32 b){return (u64)a*b%P;}
    static inline u32 plusm(u32 a,u32 b){u32 c=a+b;return c>=P?c-P:c;}
    static inline u32 minusm(u32 a,u32 b){return a>=b?a-b:a+P-b;}
    void forward(){
        for(int m=nfft/2;m>=1;m>>=1)
            for(int i=0;i<nfft;i+=2*m)
                for(int j=0;j<m;++j){
                    u32 a=f[i+j],b=f[i+j+m];
                    f[i+j]=plusm(a,b);
                    f[i+j+m]=mul(minusm(a,b),w[m+j]);
                }
    }
    // Apply the same roots, then reverse output indices. Scaling is in kernel.
    void backward(){
        for(int m=1;m<nfft;m<<=1)
            for(int i=0;i<nfft;i+=2*m)
                for(int j=0;j<m;++j){
                    u32 a=f[i+j],b=mul(f[i+j+m],w[m+j]);
                    f[i+j]=plusm(a,b);
                    f[i+j+m]=minusm(a,b);
                }
        reverse(f.begin()+1,f.end());
    }
    void init(const vl& g){
        w.resize(nfft);
        assert((P-1)%nfft==0);
        for(int m=1;m<nfft;m*=2){
            u32 a=modexp<P>(3,(P-1)/(2*m));
            assert(modexp<P>(a,m)==P-1);
            w[m]=1;
            for(int i=m+1;i<2*m;++i)w[i]=mul(w[i-1],a);
        }
        f.assign(nfft,0);
        for(int i=-K;i<=K;++i)f[(nfft+i)%nfft]=u32(g[abs(i)]%P);
        forward();
        u32 inv=modexp<P>(nfft,P-2);
        kernel.resize(nfft);
        for(int i=0;i<nfft;++i)kernel[i]=mul(f[i],inv);
    }
    void calc(const vl& x){
        fill(f.begin(),f.end(),0);
        f[0]=u32(x[0]%P);
        for(int i=1;i<(int)x.size();i++)f[i]=f[nfft-i]=u32(x[i]%P);
        forward();
        for(int i=0;i<nfft;++i)f[i]=mul(f[i],kernel[i]);
        backward();
    }
};
Transform<A> a;
Transform<B> b;
Transform<C> c;
void convolve(const vl& x,vl& y){
    assert(x.size()<=u64(nfft/2));
    assert(y.size()+K<=u64(nfft/2));
    assert(u128(*max_element(x.begin(),x.end()))*L<Q);
    a.calc(x); b.calc(x); c.calc(x);
    static const u32 inva=modexp<B>(A,B-2);
    static const u32 invab=modexp<C>(u64(A)*B%C,C-2);
    for(int i=0;i<(int)y.size();i++){
        u64 x0=a.f[i];
        u64 x1=x0+u64(A)*((b.f[i]+B-x0)*inva%B);
        u128 x2=x1+u128(u64(A)*B)*((u64(c.f[i])+C-x1%C)*invab%C);
        y[i]=u64(x2>>lgL);
    }
}
int main(){
    static_assert(sizeof(u64)==8 && sizeof(u128)==16);
    for(u32 v : {A,B,C})
        for(u32 k=2;k*k<=v;++k)assert(v%k!=0);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int scaleS,scaleL,scaleF;
    cin>>M>>d>>R>>J>>K>>scaleS>>scaleL>>scaleF;
    assert(cin&&M==1764&&d==16&&R==120000&&J==49&&K==5376);
    assert(scaleS==lgS&&scaleL==lgL&&scaleF==lgF);
    nfft=1;
    while(nfft<2*(R+J+K+1))nfft*=2;
    vl g(K+1),cost(J+1);
    u64 gt=0,last=0;
    for(int i=0;i<=K;i++){
        cin>>g[i];
        assert(g[i]<=L);gt+=g[i]*(i>0?2:1);
    }
    assert(gt==L);
    for(int i=1;i<=J;i++){
        u64 w;cin>>w;assert(w>=last&&w<=F/2);
        cost[i]=cost[i-1]+w;last=w;
    }
    assert(cin);
    assert(u128(M)*S< (u128(1)<<64));
    u64 tau=J*(F/2)-cost[J];
    a.init(g); b.init(g); c.init(g);
    // Cross-check the circular convolution on a test vector.
    vl x(R+J+K+1),y(R+J+1);
    for(int i=0;i<(int)x.size();++i)x[i]=(u64(i+3)*(i+13)*97180377ULL)%S;
    convolve(x,y);
    for(int v: {0,1,10,R/3,R,R+J}){
        u128 exact=0;
        for(int j=-K;j<=K;j++)exact+=u128(g[abs(j)])*x[abs(v+j)];
        assert(y[v]==u64(exact>>lgL));
    }
    // The array stores the action, measured in integer grid units.
    vector<int8_t> actions(u64(M)*(R+1));
    for(int u=0;u<=R;++u)x[u]=u*(F/2);
    for(int i=0;i<M;++i){
        for(int u=R+1;u<(int)x.size();++u)
            x[u]=u*(F/2)-min(u*(F/2),tau*i);
        convolve(x,y);
        auto act=actions.data()+u64(i)*(R+1);
        for(int u=0;u<=R;++u){
            u64 best=y[u]; int arg=0;
            for(int j=1;j<=J;++j){
                auto l=y[abs(u-j)]+cost[j], r=y[u+j]+cost[j];
                if(l<best){best=l;arg=-j;}
                if(r<best){best=r;arg=j;}
            }
            x[u]=best;
            act[u]=int8_t(u?arg:0);
        }
    }
    cout<<x[0]<<"\n"<<flush;
    vl mass(R+1),hist(J+1);
    mass[0]=S;
    for(int i=M-1;i>=0;--i){
        fill(x.begin(),x.end(),0);
        x[0]=mass[0];hist[0]+=mass[0];
        auto act=actions.data()+u64(i)*(R+1);
        for(int u=1;u<=R;++u){
            int j=int(act[u]),v=abs(u+j);
            x[v]+=mass[u]*(v?1:2);hist[abs(j)]+=2*mass[u];
        }
        convolve(x,mass);
        u64 m=mass[0];
        for(int u=1;u<=R;++u)m+=2*mass[u];
        assert(m<=S);
    }
    u64 m=mass[0];u128 first=0;
    for(int u=1;u<=R;++u){m+=2*mass[u];first+=u128(mass[u])*u;}
    assert((first>>64)==0);
    cout<<m<<" "<<u64(first)<<"\n";
    for(auto s:hist)cout<<s<<" ";
    cout<<"\n";
}
'''

# These are integer numerators of a proposed sequence of slopes. Their
# optimality is not needed by either inequality. They were found by
# floating-point forward/backward policy iteration on a coarser grid,
# adjusting slopes to match accepted action frequencies to Gaussian masses.
SLOPES = [
    40089024, 125106955, 215190850, 311113767, 413290973,
    522346598, 638925785, 763735635, 897559246, 1041236535,
    1195669367, 1361822148, 1540711891, 1733391648, 1940948016,
    2164451491, 2404953467, 2663388075, 2940559172, 3237029713,
    3553031292, 3888308331, 4242002126, 4612504885, 4997203133,
    5392385447, 5793073506, 6193003034, 6584614375, 6959318650,
    7308032300, 7621821605, 7892983793, 8116119274, 8289196428,
    8414107394, 8496626041, 8546001287, 8572045309, 8583832586,
    8588259925, 8589583701, 8589882408, 8589929706, 8589934380,
    8589934590, 8589934590, 8589934590, 8589934590,
]
def verify():
    if not __debug__:
        raise RuntimeError("Run the verifier with Python assertions enabled.")
    import tempfile
    M,d,R=1764,16,120000
    assert len(SLOPES)==49
    test=prepare(M,d,R,SLOPES)
    with tempfile.TemporaryDirectory(prefix='brownian-verify-') as tmp:
        tmp=pathlib.Path(tmp)
        cpp=tmp/'grid.cpp'
        exe=tmp/'grid'
        cpp.write_text(SOURCE)
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20','-UNDEBUG',str(cpp),'-o',str(exe)],check=True)
        print("Replaying backward and forward passes",flush=True)
        out=subprocess.run([str(exe)],input=test,capture_output=True,text=True)
        if out.stderr: print(out.stderr,file=sys.stderr)
        out.check_returncode()
    assert list(map(int,out.stdout.split()[:3]))==[110138443425889,1125899734197933,4986192095688107593]
    lo,hi=show(M,d,R,SLOPES,out.stdout)
    assert F(15632,100000)<lo<hi<F(15696,100000)
    print("Verified 0.15632 < C < 0.15696")
if __name__=='__main__':
    verify()
