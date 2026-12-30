from pathlib import Path
import pickle,sys
p=Path('ray'+sys.argv[1])
N,K,D,tree,cases,using=pickle.load((p/'proof').open('rb'))
jobs=[]
seen={}
def simplify(t):
 if t[0]=='split':return (*t[:3],simplify(t[3]),simplify(t[4]))
 if t[0]=='cut':return t
 m=t[1];b=bin(m)[2:]
 ref=int(b[::-1],2)
 if ref in seen:return ('rev',m,seen[ref],len(b)-1)
 # Can also use a previous symmetric branch containing the reflected mask.
 for older in seen:
  if older&ref==ref:return ('rev',m,seen[older],len(b)-1)
 seen[m]=len(jobs);jobs.append(cases[t[2]])
 return ('main',m,len(jobs)-1)
tree=simplify(tree)
print('after reflection',N,len(cases),len(jobs),flush=True)
with (p/'seeds').open('w') as f:
 for a,F,k in jobs:print(k,*[(a>>(64*j))%(1<<64) for j in range(5)],file=f)
pickle.dump((N,K,D,tree,jobs,using),(p/'proof').open('wb'))

