// Cross-check the actual search routines in this bundle against
// independent subset enumeration and explicit positive witnesses.
#define SPAN_CONTROLS
#include "span.cpp"
#include <cassert>
#include <fstream>
#include <vector>
using namespace std;
bool conflict(int i,int j) {
    int d=abs(i-j);
    if(!d)return false;
    for(int n=1;n*n<=d;n++)if(n*n==d)return true;
    return false;
}
int main(){
    mt19937 rng(700);
    limit=100000000;
    for(int i=0;i<320;i++)for(int j=0;j<320;j++)if(conflict(i,j))G[i].set(j);
    for(int trial=0;trial<2000;trial++){
        // Half of the tests choose widely spread vertices. The other
        // half choose dense induced graphs crossing a machine-word edge.
        int n=12+rng()%5;
        int len=trial%2?320:20+rng()%55;
        int offset=len==320?0:64*(1+rng()%4)-len/2;
        B c;
        vector<int> V;
        while(V.size()<n){
            int x=offset+rng()%len;
            if(!c.has(x)){ c.set(x); V.push_back(x); }
        }
        int alpha=0;
        int E[16]={};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(conflict(V[i],V[j]))E[i]|=1<<j;
        bool ok[65536];
        ok[0]=true;
        for(int q=1;q<(1<<n);q++){
            int r=q&(q-1);
            ok[q]=ok[r]&&!(E[__builtin_ctz(q)]&r);
            if(ok[q])alpha=max(alpha,__builtin_popcount(q));
        }
        assert(go(c,alpha));
        assert(!go(c,alpha+1));
    }
    printf("Both sides of the exact independence number matched on 2000 induced graphs.\n");

    ifstream input("witnesses.txt");
    int rows=0;
    while(input>>N>>K){
        vector<int> A(K),R(K);
        for(auto &v:A){input>>v; --v;}
        assert(A[0]==0 && A.back()+1==N);
        for(int i=0;i<K;i++){
            R[i]=N-1-A[K-i-1];
            for(int j=0;j<i;j++)assert(A[j]<A[i]&&!conflict(A[j],A[i]));
        }
        if(R<A)A=R;
        B a;
        for(int i=1;i<K;i++)a.set(A[i]);
        for(int C:{0,3,6,10}){
            cap=C;
            count0=spans=0;
            assert(startCheck(a));
        }
        rows++;
    }
    assert(rows==39);
    printf("All 39 larger table witnesses were retained at caps 0, 3, 6 and 10.\n");
}

