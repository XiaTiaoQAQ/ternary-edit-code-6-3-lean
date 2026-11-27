"""Generate numeric graph data and kernel-checkable row obligations."""
from pathlib import Path
from itertools import product
import sys
def graph(n):
    words=[''.join(t) for t in product('012', repeat=n)]
    deleted=[{w[:j]+w[j+1:] for j in range(n)} for w in words]
    return [sum(1<<j for j,v in enumerate(words) if sum(a!=b for a,b in zip(u,v))<=2 or deleted[i]&deleted[j]) for i,u in enumerate(words)]
def split_tree(items,test):
    if len(items)==1: return items[0][1]
    half=len(items)//2
    return '('+test(items[half][0],split_tree(items[:half],test),split_tree(items[half:],test))+')'
def generate(n):
    rows=graph(n)
    w=len(rows)
    bits=w.bit_length()
    prime=next(q for q in range(w,4*w) if len({(1<<x)%q for x in range(w)})==w)
    lookup=sum(i<<(bits*((1<<i)%prime)) for i in range(w))
    root='Graph'+str(n)
    size=12
    prefix='namespace TernaryEdit35\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    parts=[]
    declarations=[]
    for o in range(0,w,size):
        packed=sum(row<<(w*i) for i,row in enumerate(rows[o:o+size]))
        declarations.append(f'def slab{n}_{o} : Nat := {hex(packed)}\n')
        parts.append((o,f'packedRow slab{n}_{o} {w} (i-{o})'))
    get=split_tree(parts,lambda o,l,r:f'if i < {o} then {l} else {r}')
    Path(root+'.lean').write_text('import RowRange\n'+prefix+''.join(declarations)+f'def row{n} (i : Nat) : Nat := {get}\ndef pick{n} := lowIndex {hex(lookup)} {prime} {bits}\nend TernaryEdit35\n')
    stride=9
    checks=[]
    for o in range(0,w,stride):
        count=min(w-o,stride)
        name=f'{root}Rows{o:03}'
        Path(name+'.lean').write_text('import '+root+'\n'+prefix+f'theorem band{n}_{o} : rowBand {n} row{n} {o} {count} = true := by decide\nend TernaryEdit35\n')
        checks.append((o,name))
    # A balanced proof lets omega handle only one arithmetic split at a time.
    def combine(xs,ind):
        if len(xs)==1: return ind+f'exact rowBand_sound band{n}_{xs[0][0]} (by omega) (by omega)\n'
        k=len(xs)//2
        return ind+f'by_cases h{xs[k][0]} : i < {xs[k][0]}\n'+ind+'·\n'+combine(xs[:k],ind+'  ')+ind+'·\n'+combine(xs[k:],ind+'  ')
    Path(root+'Valid.lean').write_text(''.join(f'import {name}\n' for _,name in checks)+prefix+f'theorem graph{n}_valid : tableOK {n} row{n} = true := by\n  apply blocks_table\n  intro i hi\n  change i < {w} at hi\n'+combine(checks,'  ')+'end TernaryEdit35\n')
if __name__=='__main__':
    for n in map(int,sys.argv[1:]): generate(n)
