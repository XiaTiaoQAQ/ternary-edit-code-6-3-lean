from pathlib import Path
from functools import lru_cache
from make_family_four import family
from make_packed_db import pre,members
from make_tables import split_tree
from time import monotonic
import sys,json

def write_sample():
 pats=family();N=len(pats);stride=(N+7)//8;full=(1<<N)-1;ws=[list(members(x)) for x in pats]
 data=Path('vertex-ban-pool.bin').read_bytes();bans=[int.from_bytes(data[i:i+stride],'little') for i in range(0,len(data),stride)]
 @lru_cache(80000)
 def sup(c,i,d):
  x=0;offset=(9*c+d)*81
  for u in ws[i]:x|=bans[offset+u]
  return full^x
 raw=['000000','002220','011020','022100'];anchor_mask=sum(1<<int(w[1:5][::-1],3) for w in raw);anchor=pats.index(anchor_mask)
 if len(sys.argv)>1:anchor=int(sys.argv[1]);anchor_mask=pats[anchor]
 rootDs=[(d,sup(0,anchor,d)) for d in range(1,9)]
 nodes=[];seen=0;tm=monotonic();summaries=[]
 def visit(ds):
  nonlocal seen
  if not ds:raise ValueError('feasible grid')
  ix=min(range(len(ds)),key=lambda i:ds[i][1].bit_count());c,p=ds[ix];rest=ds[:ix]+ds[ix+1:];kid=[];cost=1;nodes.append(None);key=len(nodes)-1
  for v in members(p):
   seen+=1;nextDs=[]
   for d,q in rest:
    nxt=q&sup(c,v,d)
    if not nxt:break
    nextDs.append((d,nxt))
   else:
    child,work=visit(nextDs);kid.append((v,child));cost+=work
  cost+=p.bit_count();nodes[key]=(ix,kid);summaries.append([key,cost,ds]);return key,cost
 _,sz=visit(rootDs);print('anchor',anchor,hex(anchor_mask),ws[anchor],'nodes',len(nodes),'values',seen,'tree size',sz,'support cache',sup.cache_info(),'seconds',round(monotonic()-tm,2),flush=True)
 # A perfect hash gives the position of a single set bit using kernel Nat arithmetic.
 modulus=next(q for q in range(N,3*N) if len({pow(2,i,q) for i in range(N)})==N)
 lut=sum(i<<(15*pow(2,i,modulus)) for i in range(N))
 Path('AnchorHint.lean').write_text('import VertexBans\nimport TraceGrid\n'+pre+f'def fastPatternPick := lowIndex {hex(lut)} {modulus} 15\nend TernaryEdit35\n')
 parts=[]
 for j in range(0,len(nodes),80):
  mod=f'GridHints{j:05}';parts.append((j,mod));s='import AnchorHint\n'+pre;branches=[]
  for i in range(j,min(j+80,len(nodes))):
   ix,kids=nodes[i];ks='['+','.join(f'({v},{u})' for v,u in kids)+']';s+=f'private def node{i} : GridNode := ⟨{ix},{ks}⟩\n';branches.append((i,'node'+str(i)))
  s+=f'def sector{j} (i : Nat) : GridNode := '+split_tree(branches,lambda k,l,r:f'if i<{k} then {l} else {r}')+'\nend TernaryEdit35\n';Path(mod+'.lean').write_text(s)
 s=''.join('import '+mod+'\n' for _,mod in parts)+pre+'def anchorNodes (i : Nat) : GridNode := '+split_tree([(i,f'sector{i} i') for i,_ in parts],lambda k,l,r:f'if i<{k} then {l} else {r}')+'\nend TernaryEdit35\n';Path('GridAllHints.lean').write_text(s)
 def dsText(ds):return '['+', '.join(f'⟨{d},{hex(p)}⟩' for d,p in ds)+']'
 def fixture(tag,key,state):
  Path(tag+'.lean').write_text('import GridAllHints\n'+pre+f'def {tag}State : List Domain := {dsText(state)}\ntheorem {tag}Checked : walkGrid uniformSupport fastPatternPick anchorNodes 19356 9 {key} {tag}State=true := by decide\nend TernaryEdit35\n')
 short=next(s for s in summaries if 30<=s[1]<=45) if any(30<=s[1]<=45 for s in summaries) else max(summaries,key=lambda z:z[1] if z[1]<50 else -1)
 fixture('AnchorSmall',short[0],short[2]);fixture('AnchorRoot',0,rootDs);print('small fixture cost',short[1],flush=True)
 Path('grid-anchor-cases.json').write_text(json.dumps({'id':anchor,'words':ws[anchor],'root':[(a,hex(b)) for a,b in rootDs],'nodes':nodes,'summaries':[[i,n,[[d,hex(q)] for d,q in ds]] for i,n,ds in summaries]},separators=(',',':')))
if __name__=='__main__':write_sample()
