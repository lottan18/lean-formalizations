from pathlib import Path
import sys,struct
src=Path(sys.argv[1]).read_bytes()
N=int(sys.argv[2]);k=int(sys.argv[3]);cut=220
d=Path('Lott'+str(N))
d.mkdir(exist_ok=True)
top=[];jobs=[];join=[];chunk=[];idx=0;ptr=0;count=0
pre='''module
public import LottPackedCore

/-!
Square differences. A leaf records a cover of the remaining candidates
by forbidden-difference cliques. The kernel checks both branches of every
split. Only the upper bounds on the resulting subproblems are exported.
-/
open Lott.Packed
namespace Lott.SquareTable.Proof'''+str(N)+'''

set_option maxHeartbeats 100000000
set_option maxRecDepth 9000

'''
end=f'end Lott.SquareTable.Proof{N}\n'
ne=(1<<601)-1 - (1<<300) - sum((1<<(300+i*i))+(1<<(300-i*i)) for i in range(1,18))
arr=[ne>>(300-i) for i in range(N)]
shapes=[(0,)]+[(0,i*i) for i in range(1,18)]+[(0,i*i,l*l) for i in range(1,18) for j in range(1,18) for l in range(1,18) if i*i+j*j==l*l]
masks=[sum(1<<j for j in s) for s in shapes]
slots=[masks[t%32]<<(t//32) if t%32<len(masks) else 0 for t in range(16384)]
def read(a,b):
 global idx,ptr,count
 idx+=1;i=idx
 if not src[ptr]:
  count+=1;z=src[ptr+1]
  xs=struct.unpack_from('<'+str(z)+'H',src,ptr+2)
  ptr+=2+2*z
  w=0;u=0
  for x in xs:w=w<<14|x;u|=slots[x]
  assert z<=b and u&a==a,(i,a,b,z)
  return (1,a,b,i,f'(.leaf {hex(w)})')
 v=src[ptr+1]+256*src[ptr+2];ptr+=3
 l=read(a&arr[v],b-1);r=read(a^(1<<v),b)
 t=l[0]+r[0]
 if t<=cut:return (t,a,b,i,f'(.node {v} {l[4]} {r[4]})')
 return (t,a,b,i,v,l,r)
def dump(t,sink,main=False):
 n,a,b,i=t[:4]
 st=f'key{i} : Valid {hex(a)} {b} :=\n'
 cmd='public theorem ' if main else 'private theorem '
 if n<=cut:
  sink.append(f'private noncomputable def witness{i} : Tree :=\n  {t[4]}\n\n'+cmd+st+f'  ⟨witness{i}, by decide +kernel⟩\n\n')
 else:
  v,l,r=t[4:]
  if not main:
   dump(l,sink);dump(r,sink)
  sink.append(cmd+st+f'  combine (v := {v}) (inc := {hex(l[1])}) (exc := {hex(r[1])})\n    (by decide) (by decide) (by decide +kernel) (by decide +kernel) key{l[3]} key{r[3]}\n\n')
def rec(t):
 n,a,b,i=t[:4]
 if n>9000:
  rec(t[5]);rec(t[6]);dump(t,join,True)
 else:
  if not jobs or jobs[-1][0]+n>10000:jobs.append([0,[]])
  jobs[-1][0]+=n
  jobs[-1][1].append(t)
import pickle
N,K,D,tree,cases,using=pickle.load(Path('ray'+str(N),'proof').open('rb'))
roots=[]
for a,F,k in cases:
 z=read(a,k)
 roots.append(z)
 rec(z)
for j,(n,ls) in enumerate(jobs):
 lines=[]
 for t in ls:
  if t[0]>cut:
   dump(t[5],lines);dump(t[6],lines)
  dump(t,lines,True)
 name='Part%03d'%(j+1)
 (d/(name+'.lean')).write_text(pre+''.join(lines)+end)
 top.append(f'public import Lott{N}.{name}\n')
(d/'All.lean').write_text('module\n'+''.join(top)+'\n'+pre[pre.index('open Lott.Packed'):]+''.join(join)+end)

def packed(F):
 return hex(sum(x<<(5+14*i) for i,x in enumerate(F)))
hyps=' '.join(f'(h{j} : forbidDiffMax posSquareSet {D[j]} ≤ {j})' for j in sorted(using))
ids=' '.join('h'+str(j) for j in sorted(using))
seq=[];num=0;ref={}
def prove(t):
 global num
 num+=1;label='step'+str(num)
 ty,a=t[:2]
 if ty=='main':
  i=t[2];b,F,k=cases[i];ref[i]=label+' '+ids
  body=f'closed (w := {packed(F)}) key{roots[i][3]} (by decide) (by decide +kernel)'
 if ty=='rev':
  _,_,i,v=t
  body=f'mirror (v := {v}) ({ref[i]}) (by decide +kernel)'
 if ty=='cut':
  z,l,F=t[2];body=f'cut (u := {l}) (w := {packed(F)}) h{z} (by decide) (by decide +kernel)'
 if ty=='split':
  x,l,r=t[2:]
  lkey=prove(l);rkey=prove(r)
  body=f'branch (v := {x}) (l := {hex(l[1])}) (r := {hex(r[1])})\n    (by decide) (by decide +kernel) (by decide +kernel) ({lkey}) ({rkey})'
 seq.append(f'private theorem {label} {hyps} : Bound {hex(a)} {K} :=\n  {body}\n')
 return label+' '+ids
key=prove(tree)
prog=f"""module
public import LottMirror
public import Lott{N}.All

/-! Reduction of the {N} endpoint to shorter intervals, using both branches of each split. -/

open Lott.Packed Papers.arxiv_2508_03650
namespace Lott.SquareTable.Proof{N}
set_option maxHeartbeats 3000000
set_option maxRecDepth 2500
set_option exponentiation.threshold 320
set_option linter.unusedVariables false
"""
prog+='\n'.join(seq)+f"""
public theorem reduce{N} {hyps} : forbidDiffMax posSquareSet {N} ≤ {K} :=
  normalized (a := {hex(tree[1])}) (by decide) (by decide +kernel) ({key})

end Lott.SquareTable.Proof{N}

#print axioms Lott.SquareTable.Proof{N}.reduce{N}
"""
(d/'Reduce.lean').write_text(prog)
print('generated',N,len(jobs),idx,count,len(seq),sorted(using),flush=True)

