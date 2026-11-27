"""Split the three ordered occupancy profiles into independently checkable subtrees."""
from functools import lru_cache
from pathlib import Path
from make_tables import graph
g=graph(5)
masks=[sum(1<<j for j in range(243) if j%3==i) for i in range(3)]
full=(1<<243)-1
def goals(d):
    return '['+', '.join(f'({hex(masks[i])},{k})' for i,k in d)+']'
def children(p,d):
    i,k=d[0];a=p&masks[i]
    b=a&-a;v=b.bit_length()-1
    return v,(p^b,d),(p&~g[v],((i,k-1),)+d[1:])
@lru_cache(20000)
def cost(p,d):
    if not d:return 1
    i,k=d[0]
    if k==0: return 1+cost(p,d[1:])
    if not p&masks[i]:return 1
    _,l,r=children(p,d)
    return 1+cost(*l)+cost(*r)
pre='namespace TernaryEdit35\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
def make(tag,profile):
    front=[]
    joins=[]
    def split(p,d):
        claim=f'Excluded row5 {hex(p)} {goals(d)}'
        if cost(p,d)<1050:
            idx=len(front)
            name=f'slice{tag}_{idx}'
            front.append(f'theorem {name} : {claim} :=\n  scan_sound row5 pick5 248 _ _ (by decide)\n')
            return name
        i,k=d[0]
        if not k:
            a=split(p,d[1:]); proof='drop_met '+a
        else:
            v,l,r=children(p,d)
            a=split(*l);b=split(*r)
            proof=f'quota_split (v := {v}) {a} {b}'
        name=f'join{tag}_{len(joins)}'
        joins.append(f'theorem {name} : {claim} :=\n  {proof}\n')
        return name
    d=tuple((i,k) for i,k in enumerate(profile))
    root=split(full,d)
    imports=[]
    for i in range(0,len(front),6):
        module=f'Five{tag}Piece{i//6:03}'
        imports.append('import '+module+'\n')
        Path(module+'.lean').write_text('import Graph5\n'+pre+'\n'.join(front[i:i+6])+'end TernaryEdit35\n')
    Path('Five'+tag+'.lean').write_text(''.join(imports)+pre+'\n'.join(joins)+f'theorem no{tag} : Excluded row5 (fullMask 5) {goals(d)} := {root}\nend TernaryEdit35\n')
    print(tag,len(front),len(joins),flush=True)
for tag,prof in [('SevenFive',(7,5)),('SixSixFour',(6,6,4)),('SixFiveFive',(6,5,5))]:make(tag,prof)
