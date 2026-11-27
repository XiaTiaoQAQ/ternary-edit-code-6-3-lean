from pathlib import Path
from functools import lru_cache
import json, sys, gzip
from argparse import ArgumentParser
from make_tables import graph
from make_packed_db import dictionary,members,pre

def read_cases(path):
    with gzip.open(path,'rt') as source:
        yield from map(json.loads,source)

def gen(srcs,kind,partsize=4):
    tag,stem,lemma = ('K14x','PackFourteen','certified14_') if kind=='fourteen' else ('W12x','PackSixPair','certifiedSixPair_')
    masks=dictionary(); vs=[sum(1<<(32*i) for i in members(b)) for b in masks]; g=graph(6);s='';k=0
    for f in srcs:
        for raw,p0,t in read_cases(f):
            p=int(p0,16);n=int(raw,16).bit_count()
            if k%partsize==0:s='import PackedDB\nimport GeneralSeeds\n'+pre
            ix=0
            def branch(tree,a,b):
                nonlocal ix,s
                ix+=1; nm=f'{tag}{k:04}n{ix}'
                if tree[0]=='cover':
                    d=tree[1];terms=tree[2];v=sum(vs[j]*w for j,w in terms);cost=sum(w for _,w in terms)
                    ts='['+','.join(f'({j},{w})' for j,w in terms)+']'
                    # Compute the sum once, then use ten kernel-native bit shuffles for all 729 digit tests.
                    s+=f'private theorem {nm} : AtMost row6 {hex(a)} {b} :=\n  packed_leaf (d := {d}) (value := {hex(v)}) (cost := {cost}) {ts} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n'
                else:
                    i=tree[1];l=branch(tree[2],a&~(1<<i),b);r=branch(tree[3],a&~g[i],b-1)
                    s+=f'private theorem {nm} : AtMost row6 {hex(a)} {b} := split_bound (v := {i}) {l} {r}\n'
                return nm
            top=branch(t,p,35-n)
            s+=f'theorem {lemma}{k} : SeedBound {raw} := seed_checked_general {raw} {n} (by decide) (by decide) (by decide) {top}\n'
            k+=1
            if k%partsize==0:Path(f'{stem}{(k-1)//partsize:04}.lean').write_text(s+'end TernaryEdit35\n')
    if k%partsize:Path(f'{stem}{(k-1)//partsize:04}.lean').write_text(s+'end TernaryEdit35\n')
    print(k,'inputs',flush=True)
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('kind',choices=('fourteen','sixes'))
    parser.add_argument('certificate')
    args=parser.parse_args()
    gen([args.certificate],args.kind)
