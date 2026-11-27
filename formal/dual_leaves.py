"""Emit small closed equalities for integer clique-cover certificates."""
from pathlib import Path
import json
from make_tables import graph

def ids(b):
    while b:
        x=b&-b;yield x.bit_length()-1;b-=x

def planes(nums,width):
    return [sum(1<<v for v,x in nums.items() if x>>b&1) for b in range(width)]

def gen_leaf(num,p,k,scale,terms,bins):
    name=f'FixedLeaf{num}'
    defs=[]
    def emit(ops):
        idx=len(defs);tag=f'F{num}v{idx}'
        if len(ops)==1:
            i,w=ops[0];b=bins[i]
            vs=list(ids(b))
            values=dict.fromkeys(vs,w);width=w.bit_length()
            valid=f'validTerm_bucket (t := ⟨{hex(b)},0,{vs}⟩) (by decide)'
            pf=f'bucket_limit (t := {width}) ({valid}) (by decide) (by decide)'
            cap=w
        else:
            mid=len(ops)//2
            l,vl,cl,wl=emit(ops[:mid]);r,vr,cr,wr=emit(ops[mid:])
            values={**vl}
            for i,w in vr.items():values[i]=values.get(i,0)+w
            width=max(wl,wr,max(values.values()).bit_length())
            pf=f'limit_add {l}Limit {r}Limit (by decide)'
            cap=cl+cr;idx=len(defs);tag=f'F{num}v{idx}'
        bits='['+', '.join(hex(x) for x in planes(values,width))+']'
        defs.append(f'private def {tag} : List Nat := {bits}\nprivate theorem {tag}Limit : Limit row6 {tag} {cap} := {pf}\n')
        return tag,values,cap,width
    root,_,_,_=emit(terms)
    Path(name+'.lean').write_text('import DualBound\nimport Graph6\nnamespace TernaryEdit35\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2048\n'+'\n'.join(defs)+f'theorem fixedLeaf{num} : AtMost row6 {hex(p)} {k} := limit_bound (d := {scale}) {root}Limit (by decide) (by decide)\nend TernaryEdit35\n')
def main():
    src=json.loads(Path('fixed_dual.json').read_text())
    g=graph(6);bins=[int(x,16) for x in src['bins']];number=0
    def walk(t,p,k):
        nonlocal number
        if t[0]=='cover':
            gen_leaf(number,p,k,t[1],t[2],bins);number+=1;return
        v=t[1];walk(t[2],p&~(1<<v),k);walk(t[3],p&~g[v],k-1)
    walk(src['tree'],int(src['start'],16),35-len(src['fixed']))
if __name__=='__main__':main()
