"""Build the length-five extremal-code completeness certificate in bounded shards."""
from pathlib import Path
from functools import lru_cache
import json
import sys
from make_tables import graph
g=graph(5);full=(1<<243)-1
ms=[sum(1<<j for j in range(243) if j%3==i) for i in range(3)]
def qstr(d):return '['+', '.join(f'({hex(ms[i])},{k})' for i,k in d)+']'
def child(p,d):
    i,k=d[0]; a=p&ms[i];bit=a&-a
    return bit.bit_length()-1, (p^bit,d), (p&~g[bit.bit_length()-1],((i,k-1),)+d[1:])
@lru_cache(90000)
def metrics(p,d):
    if not d:return (1,1)
    if not d[0][1]:
        n,h=metrics(p,d[1:]);return n+1,h
    if not (p&ms[d[0][0]]):return 1,0
    _,l,r=child(p,d);a,b=metrics(*l);c,e=metrics(*r)
    return a+c+1,b+e
pre='namespace TernaryEdit35\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 2048\n'
def make(tag,profile):
    front=[]; joins=[]
    def visit(s,p,d):
        length,hits=metrics(p,d)
        statement=f'Classified row5 extremalMasks {hex(s)} {hex(p)} {qstr(d)}'
        if length<=1150:
            name=f'M{tag}L{len(front)}'
            if hits:
                body='classify_sound row5 pick5 extremalMasks 250 _ _ _ (by decide)'
            else:
                body='fun C hp hin hm => (scan_sound row5 pick5 250 _ _ (by decide) C hp hin hm).elim'
                body=body.replace('250 _ _',f'250 {hex(p)} {qstr(d)}')
            front.append(f'theorem {name} : {statement} :=\n  {body}\n')
            return name
        if not d[0][1]:
            a=visit(s,p,d[1:]);body='classified_drop '+a
        else:
            v,l,r=child(p,d);a=visit(s,*l);b=visit(s|(1<<v),*r)
            body=f'classified_split (v := {v}) {a} {b}'
        name=f'M{tag}J{len(joins)}'
        joins.append(f'theorem {name} : {statement} :=\n  {body}\n');return name
    d=tuple(enumerate(profile));root=visit(0,full,d)
    imports=[]
    for i in range(0,len(front),8):
        mod=f'Max{tag}P{i//8:04}'
        imports.append(mod)
        Path(mod+'.lean').write_text('import ExtremalMasks\n'+pre+'\n'.join(front[i:i+8])+'end TernaryEdit35\n')
    # Split joins into small modules if needed; this avoids elaborating 20,000 declarations at once.
    # Produce a tree of subproofs per generated file by module imports from preceding slices.
    previous=None
    for i in range(0,len(joins),700):
        mod=f'Max{tag}J{i//700:03}'
        header=('import '+previous+'\n') if previous else ''.join('import '+m+'\n' for m in imports)
        Path(mod+'.lean').write_text(header+pre+'\n'.join(joins[i:i+700])+'end TernaryEdit35\n')
        previous=mod
    Path(f'Max{tag}.lean').write_text('import '+previous+'\n'+pre+f'theorem classified{tag} : Classified row5 extremalMasks 0 (fullMask 5) {qstr(d)} := {root}\nend TernaryEdit35\n')
    print(tag,metrics(full,d),len(front),len(joins),flush=True)
if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    masks=sorted({sum(1<<(v//3) for v in seed['fixed']) for seed in data})
    assert len(masks)==78
    Path('ExtremalMasks.lean').write_text('import Graph5\nimport Classify\n'+pre+'def extremalMasks : List Nat := [\n  '+',\n  '.join(hex(x) for x in masks)+']\nend TernaryEdit35\n')
    for tag,profile in [('744',(7,4,4)),('663',(6,6,3)),('654',(6,5,4)),('555',(5,5,5))]:make(tag,profile)
