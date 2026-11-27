from pathlib import Path
from itertools import combinations
from functools import lru_cache
from make_tables import graph
from make_maxfive import pre
G=graph(5);full=(1<<243)-1
ends=[sum(1<<j for j in range(243) if j//81==a) for a in range(3)]
def qs(d):return '['+', '.join(f'({hex(ends[i])},{k})' for i,k in d)+']'
def children(p,d):
 i,k=d[0];m=ends[i];a=p&m;b=a&-a;v=b.bit_length()-1
 return v,(p^b,d),(p&~G[v],((i,k-1),)+d[1:])
@lru_cache(70000)
def size(p,d):
 if not d:return 1,1
 i,k=d[0]
 if k==0:
  n,h=size(p,d[1:]);return n+1,h
 if not (p&ends[i]):return 1,0
 _,l,r=children(p,d);n,k=size(*l);t,h=size(*r);return n+t+1,k+h

def make():
    seeds=[]
    for u,v in combinations(range(3),2):
        tag=f'{u}{v}';front=[];joins=[]
        def visit(s,p,d):
            nodes,hits=size(p,d);stmt=f'Classified row5 sixTwice {hex(s)} {hex(p)} {qs(d)}'
            if not d:
                seeds.append(s)
            if nodes<=1400 and not hits:
                name=f'W{tag}L{len(front)}';front.append(f'theorem {name} : {stmt} := fun C hp hin hm => (scan_sound row5 pick5 250 {hex(p)} {qs(d)} (by decide) C hp hin hm).elim\n');return name
            if not d:
                name=f'W{tag}L{len(front)}';front.append(f'theorem {name} : {stmt} := classify_sound row5 pick5 sixTwice 250 _ _ _ (by decide)\n');return name
            if d[0][1]==0:body='classified_drop '+visit(s,p,d[1:])
            else:
                a,l,r=children(p,d);la=visit(s,*l);ra=visit(s|(1<<a),*r);body=f'classified_split (v := {a}) {la} {ra}'
            name=f'W{tag}J{len(joins)}';joins.append(f'theorem {name} : {stmt} := {body}\n');return name
        d=((u,6),(v,6));top=visit(0,full,d);deps=[]
        for j in range(0,len(front),10):
            mod=f'DoubleSix{tag}Piece{j//10:03}';deps.append(mod);Path(mod+'.lean').write_text('import DoubleSixMasks\n'+pre+'\n'.join(front[j:j+10])+'end TernaryEdit35\n')
        Path('DoubleSix'+tag+'.lean').write_text(''.join('import '+m+'\n' for m in deps)+pre+'\n'.join(joins)+f'theorem classifiedEnd{tag} : Classified row5 sixTwice 0 (fullMask 5) {qs(d)} := {top}\nend TernaryEdit35\n')
        print(tag,size(full,d),len(front),flush=True)
    seeds=sorted(set(seeds));assert len(seeds)==6
    Path('DoubleSixMasks.lean').write_text('import Graph5\nimport Classify\n'+pre+'def sixTwice : List Nat := ['+', '.join(hex(s) for s in seeds)+']\nend TernaryEdit35\n')
if __name__=='__main__':make()
