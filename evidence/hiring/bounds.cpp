// Rigorous threshold enclosure. C++17 with assertions enabled.
// All bounds use integers only. Compile with undefined-behaviour checks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Z=int64_t;
using W=__int128_t;
constexpr int B=58,K=72,R=46;
constexpr Z S=Z(1)<<B;
Z checked(W a){assert(a>=INT64_MIN && a<=INT64_MAX);return Z(a);}
Z down(W a,W b){assert(b>0);return checked(a/b-(a%b<0));}
Z up(W a,W b){return -down(-a,b);}
struct I{Z l,h; I(Z a=0):l(a),h(a){} I(Z a,Z b):l(a),h(b){assert(a<=b);} };
I operator+(I a,I b){return {checked(W(a.l)+b.l),checked(W(a.h)+b.h)};}
I operator-(I a,I b){return {checked(W(a.l)-b.h),checked(W(a.h)-b.l)};}
I operator*(I a,I b){
    W x=W(a.l)*b.l,y=W(a.l)*b.h,z=W(a.h)*b.l,w=W(a.h)*b.h;
    return {down(min(min(x,y),min(z,w)),S),up(max(max(x,y),max(z,w)),S)};
}
I divi(I a,int b){return {down(a.l,b),up(a.h,b)};}
I times(I a,int n){assert(n>=0);return {checked(W(a.l)*n),checked(W(a.h)*n)};}
I prob(I a){return {max(Z(0),a.l),min(S,a.h)};}
I power(I a,int n){I x(S);for(;n;n/=2,a=a*a)if(n%2)x=x*a;return x;}
I reciprocal(int m,Z a){W den=W(m)*S+a;return {down(W(S)*S,den),up(W(S)*S,den)};}
I step(int m,Z a,I last){
    W den=W(m)*S+a;
    return {down(W(S)*(S+a-last.h),den),up(W(S)*(S+a-last.l),den)};
}
int band(int m,int N){int x=0;while(x*x<m)++x;return min(N,m+14*x+50);}
I trial(int m,Z a,I prev_a,I prev_q,I row){
    I p=I(S)-step(m,a,prev_a),t=reciprocal(m,a);
    assert(p.h<=S && p.l>0);
    I l=power(p,m-1), k=p*l;
    I part=I(S)-k-divi(times(t,m),m-1)*(I(S)-l);
    return k*row+prev_q*part-I(a)*t;
}
using Poly=array<I,K>;
struct Block {I p,w;array<I,R> deposit;};
Block block(int m,Z a,I prev_a,I prev_q){
    I r=reciprocal(m,a),d=step(m,a,prev_a);
    assert(d.l>0 && 4*d.h<=S && W(m)*d.h<=S);
    Poly A{},P{},C{},A2{};
    P[0]=I(S)-r;
    I power_d(S);
    int degree=0;
    for(int k=1;;k++){
        assert(k<K);
        power_d=power_d*d;
        if(power_d.h<=4){P[0]=P[0]+I(-8,0);break;}
        P[k]=I()-divi(power_d*r,k+1);
        degree=k;
    }
    I value;
    for(int k=0;k<=degree;k++)value=value+P[k];
    Block b; b.p=I(S)-d; b.w=d*value;
    // C=(1-dt)^(m-2), A=(1-r-dt)C.
    C[0]=I(S);
    for(int j=1;j<K && j<=m-2;j++)
        C[j]=divi(I()-C[j-1]*times(d,m-1-j),j);
    for(int j=0;j<K;j++)A[j]=C[j]*(I(S)-r)-(j>0?C[j-1]*d:I());
    I fac=times(d,m);
    for(int k=0;k<R;k++){
        I integral(-1,1); // analytic tail 2 e^2 / 2^K < 1/S
        for(int j=0;j<K;j++)integral=integral+divi(A[j],j+1+k);
        b.deposit[k]=prob(fac*prev_q*integral);
        if(k+1==R)break;
        for(int j=0;j<K;j++){
            I v;
            for(int l=0;l<=min(j,degree);l++)v=v+A[j-l]*P[l];
            A2[j]=v;
        }
        A=A2;
        fac=divi(fac*times(d,m+k+1),k+1);
    }
    return b;
}

I evolve(int j,int m,Block const& b,vector<Z>const& row,int bandprev,bool high){
    I mass=power(b.p,j),total;
    for(int k=0;k<=j-m;k++){
        Z x=j-k<=bandprev?row[j-k]:(high?S:0);
        total=total+mass*I(x);
        if(k==j-m)break;
        W low=W(b.w.l)*(j-k),upper=W(b.w.h)*(j-k);
        W a=W(b.p.l)*(k+1),c=W(b.p.h)*(k+1);
        assert(low>=0 && upper<32*W(S));
        if(upper*2<=a && mass.h<=8){
            total=total+I(0,mass.h);break;
        }
        mass=prob(I(down(W(mass.l)*low,c),up(W(mass.h)*upper,a)));
    }
    total=total+(j-m<R?b.deposit[j-m]:I(0,1));
    return prob(total);
}
struct Track{
    bool hi;int n;vector<Z> data;I prev_a,prev_q;int stop;
    Z take(I a){return hi?a.h:a.l;}
    Track(bool high,int N):hi(high),n(N),data(N+1){
        // floor of (e-1)*S, verified by the companion script.
        prev_a=I(495261017751401641LL,495261017751401642LL);
        prev_q=I(S)-I(reciprocal(1,prev_a.h).l,reciprocal(1,prev_a.l).h);
        stop=band(1,n);
        for(int j=1;j<=stop;j++)data[j]=take(power(prev_q,j));
    }
    Z advance(int m){
        Z lo=max(Z(0),prev_a.h-S+1),upper=2*S;
        auto test=[&](Z z){return trial(m,z,prev_a,prev_q,I(data[m]));};
        assert(test(lo).l>0 && test(upper).h<0);
        while(upper-lo>1){
            Z v=(lo+upper)/2;
            I gap=test(v);
            if((hi?gap.h:gap.l)>=0)lo=v;
            else upper=v;
        }
        Z a=hi?upper:lo;
        assert(hi?test(a).h<0:test(a).l>=0);
        auto b=block(m,a,prev_a,prev_q);
        int end=band(m,n);
        for(int j=end;j>m;j--)
            data[j]=take(evolve(j,m,b,data,stop,hi));
        prev_a=I(a);
        prev_q=I(take(I(a)*reciprocal(m,a)));
        data[m]=prev_q.l;
        stop=end;
        return a;
    }
};
int main(int argc,char** argv){
    int N=argc>=2?atoi(argv[1]):2048;
    assert(N>=2 && N<=1000000);
    Track low(false,N),high(true,N);
    cout<<1<<" "<<low.prev_a.l<<" "<<high.prev_a.h<<"\n";
    for(int m=2;m<=N;m++){
        Z a=low.advance(m),b=high.advance(m);
        assert(a<=b);
        cout<<m<<" "<<a<<" "<<b<<"\n";
    }
}
