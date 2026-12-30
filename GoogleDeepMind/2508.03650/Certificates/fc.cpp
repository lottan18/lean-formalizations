#include <cstdio>
#include <chrono>
#include <cstring>
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <random>
#include <vector>
#include <cstdint>
using namespace std;
using W = unsigned long long;
#ifndef S
#define S 5
#endif
struct B {
 W a[S];
 inline bool nonempty()const{W z=0;for(auto w:a)z|=w;return z;}
 inline B operator&(B b)const{for(int i=0;i<S;i++)b.a[i]&=a[i];return b;}
 inline B operator^(B b)const{for(int i=0;i<S;i++)b.a[i]^=a[i];return b;}
 inline B operator|(B b)const{for(int i=0;i<S;i++)b.a[i]|=a[i];return b;}
 inline void drop(B b){for(int i=0;i<S;i++)a[i]&=~b.a[i];}
 inline int first() const {
  for (int i=0;i<S;i++) if(a[i]) return 64*i+__builtin_ctzll(a[i]);
  return 320;
 }
 inline int size() const {int n=0;for(auto w:a)n+=__builtin_popcountll(w);return n;}
 inline void set(int i){a[i/64]|=W(1)<<(i%64);}
 inline bool has(int i)const{return a[i/64]>>(i%64)&1;}
 inline void del(int i){a[i/64]&=~(W(1)<<(i%64));}
 inline void keep(const B &m) {for(int j=0;j<S;j++)a[j]&=m.a[j];}
};
int N,K,mode,pen,budget;
B M[320],G[320],mask;
long long nodes,limit,leaves;
struct Tr{int p,q,r;};
Tr tri[1600];int tc;
int id[300][300];
int o[320],deg[320];
struct Cover{int n;unsigned short w[100];} w;
inline void add(int p,int q=-1,int r=-1){
 if(q<0){w.w[w.n++]=p*32;return;}
 if(p>q)swap(p,q);
 if(r<0){w.w[w.n++]=p*32+id[q-p][0];return;}
 if(r<p){swap(p,r);swap(q,r);}else if(r<q)swap(q,r);
 w.w[w.n++]=p*32+id[q-p][r-p];
}
void init(){
 int c=0;
 for(int i=1;i<=17;i++)id[i*i][0]=++c;
 for(int i=1;i<=17;i++)for(int j=1;j<=17;j++)for(int k=1;k<=17;k++)
 if(i*i+j*j==k*k)id[i*i][k*k]=++c;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  int d=abs(i-j),v=sqrt(d);
  if(v*v!=d)M[i].set(j);else if(d)G[i].set(j);
 }
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(G[i].has(j))for(int k=j+1;k<N;k++)if(G[i].has(k)&&G[j].has(k))
 tri[tc++]={i,j,k};
 mask=M[0];
}
int rec;
bool pairs(B a,int k,int n){
 if(n<=k){while(a.nonempty()){int p=a.first();a.del(p);add(p);}return true;}
 if(n>k*2 || ++rec>budget)return false;
 int best=999,x=-1;
 for(B b=a;b.nonempty();){
  int j=b.first();b.del(j);
  int d=(G[j]&a).size();if(d<best){best=d;x=j;if(d<=1)break;}
 }
 int t=w.n;
 a.del(x);B b=G[x]&a;
 while(b.nonempty()){
  int m=1000,y=-1;
  for(B r=b;r.nonempty();){int j=r.first();r.del(j);int d=(G[j]&a).size();if(d<m)m=d,y=j;}
  add(x,y);
  B tmp=a;tmp.del(y);
  if(pairs(tmp,k-1,n-2))return true;
  w.n=t;if(best==1||rec>budget)return false;
  b.del(y);
 }
 if(n<k*2){add(x);if(pairs(a,k-1,n-1))return true;w.n=t;}
 return false;
}
bool cover(B a,int k){
 w.n=0;
 int n=a.size();
 if(n>3*k)return false;
 if(n>2*k){
  B used={};
  int v[1500],t=0;
  int h[320]={};
  for(int j=0;j<tc;j++){
   auto [p,q,r]=tri[j];if(!a.has(p)||!a.has(q)||!a.has(r))continue;
   v[t++]=j;h[p]++;h[q]++;h[r]++;used.set(p);used.set(q);used.set(r);
  }
  if(used.size()<3*(n-2*k))return false;
  while(t>0){
   int best=10000,s=-1;
   for(int l=0;l<t;){
    auto [p,q,r]=tri[v[l]];if(!a.has(p)||!a.has(q)||!a.has(r)){v[l]=v[--t];continue;}
    int cost=32*(h[p]+h[q]+h[r])+(G[p]&a).size()+(G[q]&a).size()+(G[r]&a).size();
    if(cost<best)best=cost,s=v[l];
    l++;
   }
   if(s<0)break;
   auto [p,q,r]=tri[s];add(p,q,r);a.del(p);a.del(q);a.del(r);n-=3;k--;
  }
  if(n>2*k)return false;
 }
 rec=0;return pairs(a,k,n);
}
int pick(B a,int k){
 int m=-100000,x=-1;
 int h[320]={};
 if(pen)for(int j=0;j<tc;j++){auto [p,q,r]=tri[j];if(a.has(p)&&a.has(q)&&a.has(r))h[p]++,h[q]++,h[r]++;}
 for(B u=a;u.nonempty();){
  int i=u.first();u.del(i);
  int cost=(G[i]&a).size()*32-pen*h[i];
  if(cost>m)x=i,m=cost;
 }
 return x;
}
FILE* file=nullptr;
bool prove(B a,int k){
 nodes++;
 if(cover(a,k)){
  leaves++;
  if(file){putc(0,file);putc(w.n,file);fwrite(w.w,2,w.n,file);}
  return true;
 }
 if(k<=0 || nodes>limit){if(k<=0)fprintf(stderr,"counterexample!\n");return false;}
 int x=pick(a,k);
 if(file){putc(1,file);putc(x,file);putc(x>>8,file);}
 auto inc=a&M[x];a.del(x);
 return prove(inc,k-1)&&prove(a,k);
}
double est(B a,int k){
 if(cover(a,k))return 1;
 if(k<=0)abort();
 int x=pick(a,k);
 double prob=.19;
 if(rand()/double(RAND_MAX)<prob)return est(a&M[x],k-1)/prob;
 a.del(x);return est(a,k)/(1-prob);
}
int main(int argc,char**argv){
 N=atoi(argv[1]);pen=atoi(argv[2]);budget=atoi(argv[3]);limit=atoll(argv[4]);init();
 int count=0;auto t=chrono::steady_clock::now();
 if(argc>5)file=fopen(argv[5],"wb");
 while(scanf("%d",&K)==1){
  for(int j=0;j<5;j++)if(scanf("%llu",&mask.a[j])!=1)return 2;
  if(!prove(mask,K)){fprintf(stderr,"stopped at %d: %lld\n",count,nodes);return 1;}
  count++;
 }
 if(file)fclose(file);
 printf("N=%d subproblems=%d leaves=%lld seconds=%.2f\n",N,count,leaves,chrono::duration<double>(chrono::steady_clock::now()-t).count());
}
