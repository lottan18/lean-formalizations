// Exact non-Lean independent-set search for positive square differences.
// Input N K limit cap. A direct search (cap=0) asks whether any K points
// of [0,N-1] work. With cap>0 the negative answer also uses D[1..K-2]
// below as lower bounds on the span of every smaller ordered subset.
// D[j] is the minimum of x_j-x_0 for j+1 points (zero-based indexing).
// A single negative result with cap>0 is conditional on those earlier rows.
// Reflection is tracked only while equally many extreme gaps are tied.
#include <cstdio>
#include <algorithm>
#include <cmath>
#include <chrono>
#include <cstdlib>
#include <random>
#include <cstdint>
using namespace std;
using W=uint64_t;
constexpr int LEN=5;
const int LENBITS=64*LEN;
#define each for(int i=0;i<LEN;i++)
struct B{
 W a[LEN]={};
 inline B operator&(const B &b)const{ B x; each x.a[i]=a[i]&b.a[i];return x; }
 inline B operator|(const B &b)const{ B x; each x.a[i]=a[i]|b.a[i];return x; }
 inline B drop(const B &b)const{ B x; each x.a[i]=a[i]&~b.a[i];return x; }
 inline B operator>>(int n)const{ B x; int w=n/64,s=n%64; for(int i=0;i+w<LEN;i++)x.a[i]=(a[i+w]>>s)|((s&&i+w+1<LEN)?a[i+w+1]<<(64-s):W(0));return x; }
 inline B operator<<(int n)const{ B x; int w=n/64,s=n%64; for(int i=w;i<LEN;i++)x.a[i]=(a[i-w]<<s)|((s&&i>w)?a[i-w-1]>>(64-s):W(0));return x; }
 inline int size()const{int x=0;each x+=__builtin_popcountll(a[i]);return x;}
 inline int head()const{each if(a[i])return 64*i+__builtin_ctzll(a[i]);return LENBITS;}
 inline bool nonempty()const{W y=0;each y|=a[i];return y!=0;}
 inline bool has(int v)const{return a[v/64]>>(v%64)&1;}
 inline void set(int v){a[v/64]|=W(1)<<(v%64);}
 inline void del(int v){a[v/64]&=~(W(1)<<(v%64));}
};
B G[LENBITS];

template<int A,int C> inline void tri(B &a,int &k){
 B t=a&(a>>A)&(a>>C);
 if(!t.nonempty())return;
 // A square difference C between the two extreme points.
 // Select a disjoint family greedily from the possible initial vertices.
 while(t.nonempty()){
   int x=t.head();
   t.del(x);a.del(x);a.del(x+A);a.del(x+C);k--;
   if(x+A<LENBITS)t.del(x+A);
   if(x+C<LENBITS)t.del(x+C);
   t.del(x+C-A);
 }
}
// Sufficient condition for alpha(a) <= k. We need a cover by at most k cliques.
inline bool colored(B a,int k){
 if(a.size()>3*k)return false;
 tri<9,25>(a,k);tri<16,25>(a,k);
 tri<36,100>(a,k);tri<64,100>(a,k);
 if constexpr(LENBITS>169){tri<25,169>(a,k);tri<144,169>(a,k);}
 if constexpr(LENBITS>225){tri<81,225>(a,k);tri<144,225>(a,k);}
 int deficit=a.size()-k;
 if(deficit>k)return false;
 while(deficit>0){
  if(!a.nonempty())return false;
  int x=a.head();a.del(x);
  B t=G[x]&a;
  if(t.nonempty()){a.del(t.head());deficit--;}
 }
 return true;
}
inline int pick(B a){
 int x=-1,b=-1;
 each{
   for(W u=a.a[i];u;u&=u-1){
    int v=64*i+__builtin_ctzll(u);
    int d=(a&G[v]).size();
    if(d>b)b=d,x=v;
   }
 }
 return x;
}
long long count0=0,limit;
// Is there an independent set of cardinality >= k? A negative answer
// requires a cover by <= k-1 cliques, or both recursive cases failing.
bool go(B a,int k){
 if(++count0>limit)return false;
 if(k<=0)return true;
 while(!colored(a,k-1)){
  int x=pick(a);a.del(x);
  if(go(a.drop(G[x]),k-1))return true;
  if(count0>limit)return false;
 }
 return false;
}

int N,K;
const int D[]={0,2,5,7,10,12,15,17,20,22,34,37,42,47,52,57,65,67,70,72,80,85,91,96,101,106,111,117,119,124,130,132,137,143,145,150,156,158,163,188,198,202,205,207,218,222,235,241,247,252,257,262,265,268,282,284,287,292};

int X[64],cap;
B lo[LENBITS+1],hi[LENBITS+1];
long long spans;
bool ends(B a,int l,int r,bool mirror){
 if(count0>limit||spans>limit)return false;
 if(l>r)return true;
 if(!a.nonempty())return false;
 ++spans;
 int u=LENBITS-1,v=0;
 for(int t=r+1;t<K;t++)u=min(u,X[t]-D[t-l]);
 for(int t=0;t<l;t++)v=max(v,X[t]+D[r-t]);
 if(u<0||v>=N)return false;
 B p=a&hi[u],q=a&lo[v];
 if(!p.nonempty()||!q.nonempty())return false;
 int i=p.size(),j=q.size();
 if((min(i,j)>cap||l+(K-1-r)>=12)&&!(mirror&&l!=K-1-r))return go(a,r-l+1);
 // When a first position of a mirrored pair has already been chosen,
 // the new last point must be at most its mirror image.
 if(mirror&&l>K-1-r){
  if(X[K-1]<X[K-1-r])return false;
  q=q&hi[X[K-1]-X[K-1-r]];
  j=q.size();
 }
 if((mirror&&l<=K-1-r)||(!mirror&&i<=j)){
  while(p.nonempty()){
   int x=p.head();p.del(x);X[l]=x;
   if(ends((a&lo[x+1]).drop(G[x]),l+1,r,mirror))return true;
  }
 }else{
  while(q.nonempty()){
   int x=q.head();q.del(x);X[r]=x;
   if(ends((a&hi[x]).drop(G[x]).drop(lo[x]),l,r-1,
           mirror&&(x+X[K-1-r]==X[K-1])))return true;
  }
 }
 return false;
}

bool startCheck(B a){
 if(cap<=0)return go(a,K-1);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  if(j>=i)lo[i].set(j);
  if(j<=i)hi[i].set(j);
 }
 X[0]=0;
 for(int z=N-1;z>=D[K-2]+2;z--)if(a.has(z)){
  a.del(z);X[K-1]=z;
  if(ends(a.drop(G[z]),1,K-2,true))return true;
 }
 return false;
}
#ifndef SPAN_CONTROLS
int main(int argc,char**argv){
 if(argc!=5)return 1;
 N=atoi(argv[1]);K=atoi(argv[2]);limit=atoll(argv[3]);
 if(N>LENBITS||N<1||K>59||K<3)return 1;
 B a;
 for(int i=0;i<N;i++){
  a.set(i);
  for(int j=0;j<N;j++){
   int d=abs(i-j),u=int(sqrt(d));if(d&&u*u==d)G[i].set(j);
  }
 }
 a.del(0); a=a.drop(G[0]);
 auto start=chrono::steady_clock::now();
 cap=atoi(argv[4]);bool yes=startCheck(a);
 double seconds=chrono::duration<double>(chrono::steady_clock::now()-start).count();
 printf("%d target %d cap%d %lld s%lld %.3fs %s\n",N,K,cap,count0,spans,seconds,yes?"found":count0>limit||spans>limit?"unfinished":"none");
}

#endif

