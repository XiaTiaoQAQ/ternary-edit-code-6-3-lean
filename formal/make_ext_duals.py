from pathlib import Path
import json
from dual_leaves import gen_leaf
from make_tables import graph
g=graph(6)
pre='namespace TernaryEdit35\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 2048\n'
def gen(index,d):
    num=f'{index:02}'
    bins=[int(s,16) for s in d['bins']]
    dependencies=[];joins=[]
    def node(t,p,k):
        if t[0]=='cover':
            tag=f'E{num}N{len(dependencies)}'
            gen_leaf(tag,p,k,t[1],t[2],bins)
            dependencies.append('FixedLeaf'+tag)
            return 'fixedLeaf'+tag
        v=t[1];l=node(t[2],p&~(1<<v),k);r=node(t[3],p&~g[v],k-1)
        tname=f'E{num}Join{len(joins)}'
        joins.append(f'private theorem {tname} : AtMost row6 {hex(p)} {k} := split_bound (v := {v}) {l} {r}\n')
        return tname
    root=node(d['tree'],int(d['start'],16),35-len(d['fixed']))
    mask=sum(1<<(v//3) for v in d['fixed'])
    Path(f'PinnedSeed{num}.lean').write_text('import SeedFacts\n'+''.join(f'import {m}\n' for m in dependencies)+pre+'\n'.join(joins)+f'theorem pinnedSeed{num} : SeedBound {hex(mask)} := seed_checked {hex(mask)} (by decide) (by decide) {root}\nend TernaryEdit35\n')
if __name__=='__main__':
    for index,seed in enumerate(json.loads(Path('extremal15.json').read_text())):
        gen(index,seed)
