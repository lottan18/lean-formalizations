from pathlib import Path
import sys,collections,pickle,csv
V=[0]+[int(l['Table 1']) for l in csv.DictReader(open('../../../Table1.csv'))]
D=[max(i for i in range(301) if V[i]==j) for j in range(59)]
N,cap,ml=map(int,sys.argv[1:4])
K=V[N]
p=Path('bal'+str(N));p.mkdir(exist_ok=True)
ne=(1<<601)-1 - (1<<300) - sum((1<<(300+i*i))+(1<<(300-i*i)) for i in range(1,18))
arr=[ne>>(300-i) for i in range(N)]
stats=collections.Counter();cases=[];using=set();seen=set()
def run(a,F,k):
 m=a+sum(1<<i for i in F)
 b=bin(m)[2:]
 ref=int(b[::-1],2)
 if ref in seen:
  stats['sym']+=1
  return ('sym',m,ref,len(b)-1)
 t=descend(a,F,k)
 seen.add(m)
 return t
def descend(a,F,k):
 assert k+len(F)==K
 if sum(stats.values())>300000:raise RuntimeError
 m=a+sum(1<<i for i in F)
 if not a:
  stats['main']+=1;cases.append((a,F,k));return ('main',m,len(cases)-1)
 lo=(a&-a).bit_length()-1;hi=a.bit_length()-1
 L=sorted([i for i in F if i<lo],reverse=True)
 R=sorted([i for i in F if i>hi])
 for l in [lo]+L:
  for r in [hi]+R:
   z=V[r-l+1]
   if z>=K:continue
   outside=[i for i in F if not l<=i<=r]
   if len(outside)+z<=K:
    using.add(z);stats['cut']+=1;return ('cut',m,(z,l,outside))
 u=hi-D[k];v=lo+D[k]
 for i,x in enumerate(R):
  if k+i+1<K:u=min(u,x-D[k+i+1])
 for i,x in enumerate(L):
  if k+i+1<K:v=max(v,x+D[k+i+1])
 l=bin(a&((1<<max(0,u+1))-1)).count("1")
 r=bin(a>>v).count("1")
 if min(l,r)==0:raise Exception((a,F,k,lo,hi,u,v))
 if min(l,r)>cap or len(F)>=ml:
  stats['main']+=1;cases.append((a,F,k));return ('main',m,len(cases)-1)
 x=(lo if len(L)<len(R) else hi if len(L)>len(R) else lo if l<=r else hi)
 stats['branches']+=1
 return ('split',m,x,run(a&arr[x],F+[x],k-1),run(a^(1<<x),F,k))
root=run(arr[0]&((1<<N)-1),[0],K-1)
print(N,K,stats,'prior',sorted(using),flush=True)
with (p/'seeds').open('w') as f:
 for a,F,k in cases:print(k,*[(a>>(64*j))%(1<<64) for j in range(5)],file=f)
pickle.dump((N,K,D,root,cases,using),(p/'proof').open('wb'))

