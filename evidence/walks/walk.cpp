#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
// Encode each coordinate in one 5-bit block of a signed integer.
// At n<=12 a difference between two coordinates has abs value <32.
constexpr int N=12;
using I=std::int64_t;
I prefix[N+1], moveBy[2*N+1], count[N+1][N+1][N+1], walk[N+1][N+1], poly[N+1][N+1];
bool contains(I y,int lo,int hi) {
 for (int j=lo; j<=hi; ++j) if(prefix[j]==y) return true;
 return false;
}
// Paths and first returns, enumerated independently.
void strict(int n,int k) {
 ++walk[n][k];
 if(n==N) return;
 for(int t=0;t<=2*k;t++) {
  I y=prefix[n]+moveBy[t];
  int l=k+(t==2*k);
  if(!y) { ++poly[n+1][l]; continue; }
  if(contains(y,1,n)) continue;
  prefix[n+1]=y;
  strict(n+1,l);
 }
}
// Chain of immediately preceding hits. The last completed walk occupies
// prefix[a..b] and the next restricted one prefix[b..n].
void hit(int n,int k,int r,int a,int b) {
 if(n==N) return;
 for(int t=0;t<=2*k;t++) {
  I y=prefix[n]+moveBy[t];
  if(contains(y,b,n)) continue;
  int l=k+(t==2*k);
  prefix[n+1]=y;
  if(contains(y,a,b-1)) {
   ++count[n+1][r+1][l];
   hit(n+1,l,r+1,b,n+1);
  } else hit(n+1,l,r,a,b);
 }
}
int main(){
 for(int i=0; i<N; ++i) {
  moveBy[2*i]=I(1)<<(5*i);
  moveBy[2*i+1]=-moveBy[2*i];
 }
 strict(0,0);
 prefix[1]=1;
 hit(1,1,0,0,1);
 for (int n=0;n<=N;n++) for(int k=0;k<=n;k++){
  std::cout<<n<<" "<<k<<" "<<walk[n][k]<<" "<<poly[n][k];
  for(int r=1;r<n;r++) std::cout<<" "<<count[n][r][k];
  std::cout<<"\n";
 }
}
