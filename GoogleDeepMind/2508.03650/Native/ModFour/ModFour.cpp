// Independent exact upper bounds for square-difference-free sets in [1,N].
// Table 1 of Dean, Havard, Hawkins, Heard, Lott and Rice, arXiv:2508.03650v1.
// This is a separate C++ calculation, not a proof checked by the Lean kernel.
//
// clang++ -std=c++17 -O3 ModFour.cpp -o ModFour
// ./ModFour           Check all endpoints from 188 to 300, in order.
// ./ModFour 188 39    Check a single upper bound directly.
// Or run two independent processes on separate cores.
// ./ModFour --part1   Endpoints 188 through 268 and the endpoint 300.
// ./ModFour --part2   Endpoints 282 through 292.
//
// Only standard headers and the GCC/Clang unsigned 128-bit integer extension
// are needed. No external solvers, floating-point decisions or data files.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using W = __uint128_t;
using Clock = chrono::steady_clock;
inline W bit(int i){return W(1)<<i;}
inline int first(W x){return uint64_t(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
inline int countBits(W x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
bool square(int x){int y=0;while(y*y<x)++y;return y*y==x;}

// Write each integer as 4j+r. A square difference within a class is
// equivalent to a square difference between its j's. Thus all four
// classes carry the same graph restricted to different subsets of [0,75).
constexpr int WIDTH=75, HASH_BITS=22, BASE=22;
W E[WIDTH]; // closed neighborhoods in this graph
uint8_t dp[1<<BASE];
struct Entry {uint64_t lo,hi;};
Entry cache[1<<HASH_BITS];

void init(){
  for(int i=0;i<WIDTH;i++)for(int j=0;j<WIDTH;j++)
    if(square(abs(i-j)))E[i]|=bit(j);
  for(int a=1;a<(1<<BASE);a++){
    int v=first(a);
    dp[a]=max<int>(dp[a&(a-1)],1+dp[a&~E[v]]);
  }
}

// Exact independence number in one class. Translating to zero does not
// change the graph. Cache keys are compared in full. The high word has
// at most eleven significant bits, so the low byte can hold the answer
// after shifting the high word left by eight.
int alpha(W a){
  if(!a)return 0;
  a>>=first(a);
  if(a<(1<<BASE))return dp[(int)a];
  uint64_t lo=a,hi=a>>64;
  Entry &entry=cache[((lo^hi)*0x9e3779b97f4a7c15ULL)>>(64-HASH_BITS)];
  if(entry.lo==lo&&(entry.hi>>8)==hi)return entry.hi&255;
  int ret=-1,d=WIDTH+1,z=-1;
  for(W w=a;w;w&=w-1){
    int v=first(w),t=countBits(E[v]&a);
    // A vertex with a clique for its open neighborhood belongs to some
    // maximum solution. Exchange any chosen neighbor for this vertex.
    if(t<=2){ret=1+alpha(a&~E[v]);break;}
    if(t==3){
      W neighbors=E[v]&a&~bit(v);
      if((E[first(neighbors)]&neighbors)==neighbors){
        ret=1+alpha(a&~E[v]);break;
      }
    }
    if(t<d){d=t;z=v;}
  }
  if(ret<0){
    // Every maximum independent set meets the closed neighborhood of z.
    W remaining=a,nb=E[z]&a;
    ret=0;
    while(nb){
      int v=first(nb);nb-=bit(v);
      ret=max(ret,1+alpha(remaining&~E[v]));
      remaining-=bit(v);
    }
  }
  entry={lo,(hi<<8)|uint64_t(ret)};
  return ret;
}

// An inexpensive upper bound by partition into short intervals.
int chunks(W s,int cap,int width){
  int h=0;
  while(s){
    s>>=first(s);
    h+=alpha(s&(bit(width)-1));
    if(h>=cap)return cap;
    s>>=width;
  }
  return h;
}

struct Search {
  W U[4]={},fromA[4][WIDTH]={},toC[4][WIDTH]={};
  int capB,capC,capD,remaining;
  int cutoff=23; // affects only the choice of valid upper bound
  long long tested=0,surviving=0,nodes=0;

  // As squares are 0 or 1 modulo 4, there are no edges between opposite
  // classes. After fixing A, the other three form the path B--C--D.
  // Return true iff the three masks contain an independent set of size
  // at least t respecting the individual remaining caps bt,c,dt.
  bool path(W B,W C,W D,int bt,int c,int dt,int t){
    ++nodes;
    if(t<=0)return true;
    if(bt+dt+c<t)return false;
    int bx=bt?alpha(B):0,x=min(bx,bt),dz=dt?alpha(D):0,z=min(dt,dz);
    if(x+c+z<t)return false;
    if(!x&&!z)return alpha(C)>=t;
    int y=c,cs=countBits(C);
    bool wide=cutoff==35;
    if(cs<=cutoff)y=min(c,alpha(C));
    else if(cs<3*c)y=chunks(C,c,wide?32:22);
    if(x+z+y<t)return false;

    // Heuristic only. Select a low-degree vertex at either end and prefer
    // one with many neighbors in C. This does not remove any alternatives.
    int best=-10000,at=-1,which=1;
    for(int w=1;w<=3;w+=2){
      if(w==1?!x:!z)continue;
      W a=w==1?B:D;
      int add=(w==1?bx==x:dz==z)?30:0;
      for(W v=a;v;v&=v-1){
        int i=first(v);
        int p=add+countBits(toC[w][i]&C)*(wide?8:12)-(wide?40:64)*countBits(E[i]&a);
        if(p>best){at=i;best=p;which=w;}
      }
    }
    W a=which==1?B:D;
    W nb=a&E[at];
    // If the end meets the closed neighborhood, condition on its first
    // chosen member and remove that member's neighbors in both classes.
    while(nb){
      int v=first(nb);nb-=bit(v);
      W b2=a&~E[v],c2=C&~toC[which][v];
      if(which==1){
        if(path(b2,c2,D,x-1,y,z,t-1))return true;
      }else{
        if(path(B,c2,b2,x,y,z-1,t-1))return true;
      }
      a-=bit(v);
    }
    // Missing the neighborhood lowers the independence number of the
    // end class by at least one. Otherwise the center could be adjoined.
    if(which==1){
      if(min(x,bx-1)+y+z<t)return false;
      return path(a,C,D,min(x,bx-1),y,z,t);
    }
    if(x+y+min(z,dz-1)<t)return false;
    return path(B,C,a,x,y,min(z,dz-1),t);
  }

  // Enumerate A in increasing order. Its odd square neighbors are removed
  // from B and D. The middle class C is opposite A and stays unchanged.
  bool visit(W allowed,W B,W D,int need){
    if(need==0){
      tested++;
      if(capC+min(alpha(B),capB)+min(alpha(D),capD)<remaining)return false;
      surviving++;
      return path(B,U[2],D,capB,capC,capD,remaining);
    }
    while(allowed&&alpha(allowed)>=need){
      int v=first(allowed);allowed-=bit(v);
      if(visit(allowed&~E[v],B&~fromA[1][v],D&~fromA[3][v],need-1))return true;
    }
    return false;
  }
};

struct Case {
  int N,K,prev; // prev>0 refers to an earlier verified D(prev) <= K-1
};

// A translated nonempty candidate contains 0, so no positive square is
// possible. Optionally pin the first two and last two members 0,a,c,d.
bool test(Case row,int a,int c,int d,Clock::time_point start){
  int N=row.N,T=row.K+1;
  bool endPairs=row.prev!=0;
  int anchors[4]={0,a,c,d};
  for(int offset=0;offset<4;offset++){
    Search s;
    s.cutoff=N==282?26:((!endPairs&&(N<300||offset==0))?35:23);
    int forced[4]={};
    if(endPairs)for(int i:anchors)++forced[(i+4-offset)%4];
    for(int i=0;i<N;i++){
      if(endPairs){
        if(i<=a||i>=c)continue;
        bool bad=false;
        for(int v:anchors)if(square(abs(i-v)))bad=true;
        if(bad)continue;
      }else if(i>0&&square(i))continue;
      int p=(i+4-offset)%4;
      s.U[p]|=bit(i/4);
      for(int j=0;j<N;j++)if(square(abs(i-j))){
        int q=(j+4-offset)%4;
        if(p==0)s.fromA[q][i/4]|=bit(j/4);
        if(q==2)s.toC[p][i/4]|=bit(j/4);
      }
    }
    // A is the first largest class in residue order 0,1,2,3. The
    // earlier classes are strictly smaller. h includes the anchors.
    int maxA=forced[0]+alpha(s.U[0]);
    for(int h=maxA;4*h-offset>=T;--h){
      int need=h-forced[0];
      s.capB=h-(offset==3)-forced[1];
      s.capC=h-(offset>=2)-forced[2];
      s.capD=h-(offset>=1)-forced[3];
      if(min({need,s.capB,s.capC,s.capD})<0)continue;
      s.remaining=T-(endPairs?4:0)-need;
      W allowed=s.U[0];
      if(endPairs){
        s.capC=min(s.capC,alpha(s.U[2]));
        if(min(s.capB,alpha(s.U[1]))+min(s.capD,alpha(s.U[3]))+s.capC<s.remaining)continue;
      }else if(offset==0){
        allowed&=~bit(0);
        --need;
      }
      s.tested=s.surviving=s.nodes=0;
      bool found=s.visit(allowed,s.U[1],s.U[3],need);
      printf("%d,%d,%d,%d,%d,%d,%d,%d,%lld,%lld,%lld,%.4f,%s\n",
        N,T-1,row.prev,a,c,d,offset,h,s.tested,s.surviving,s.nodes,
        chrono::duration<double>(Clock::now()-start).count(),
        found?"COUNTEREXAMPLE":"PASS");
      fflush(stdout);
      if(found)return false;
    }
  }
  return true;
}

bool check(Case row){
  auto start=Clock::now();
  int N=row.N,L=row.prev;
  if(!L)return test(row,0,0,0,start);
  // A counterexample of size K+1 has at least two vertices in the first
  // N-L positions and two in the last N-L positions. These ends are
  // disjoint because L>N/2. Reflect so the first gap does not exceed the
  // last gap. Translate again so the first member is zero.
  if(2*L<=N||row.K<4)return false;
  for(int a=2;a<N-L;a++)
    for(int d=N-1;d>=L+a;--d)
      for(int j=a;j<=d-L;j++){
        int c=d-j;
        if(square(a)||square(j)||square(c)||square(d)||square(c-a)||square(d-a))continue;
        if(!test(row,a,c,d,start))return false;
      }
  return true;
}

int parse(const char *s){
  if(!*s)return -1;
  int value=0;
  for(;*s;s++){
    if(*s<'0'||*s>'9')return -1;
    value=10*value+(*s-'0');
    if(value>300)return -1;
  }
  return value;
}

int main(int argc,char**argv){
  init();
  puts("N,K,previous,second,penultimate,last,residue,max_size,patterns,survivors,path_nodes,seconds,result");
  if(argc==3){
    int N=parse(argv[1]),K=parse(argv[2]);
    if(N<1||N>300||K<0||K>=300)return 2;
    return check({N,K,0})?0:1;
  }
  int part=0;
  if(argc==2&&!strcmp(argv[1],"--part1"))part=1;
  else if(argc==2&&!strcmp(argv[1],"--part2"))part=2;
  else if(argc!=1)return 2;
  // The three direct splits use D(X+Y) <= D(X)+D(Y), by cutting the
  // interval and translating the second part. D(2), D(5) are checked here.
  const Case rows[]={{2,1,0},{5,2,0},{188,39,0},{198,40,0},{202,41,0},{205,42,0},
    {207,43,-2},{218,44,0},{222,45,0},{235,46,0},{241,47,0},
    {247,48,241},{252,49,247},{257,50,252},{262,51,257},{265,52,262},
    {268,53,265},{282,54,0},{284,55,-2},{287,56,-5},{292,57,287},{300,58,0}};
  int bound[301];
  fill(bound,bound+301,301);
  for(auto row:rows){
    int N=row.N,K=row.K,L=row.prev;
    if(part && N>5 && (282<=N&&N<=292 ? 2 : 1)!=part)continue;
    if(L<0){
      if(bound[-L]+bound[N+L]>K)return 2;
    }else{
      if(L&&bound[L]>K-1)return 2;
      if(!check(row))return 1;
    }
    bound[N]=K;
    fprintf(stderr,"D(%d) <= %d passed\n",N,K);
  }
  return 0;
}
