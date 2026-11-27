from pathlib import Path
from collections import defaultdict
from math import ceil
import json
from make_tables import split_tree
from make_packed_db import pre
from make_pinned14 import read_cases

def seeds():
    return [int(row[0],16) for row in read_cases('size14.jsonl.gz')]

def perfect_hash(xs):
    n=len(xs);buckets=4001;slots=16384
    for prime in (65521,65519,65537,104729,524287,999983,1073741827):
        groups=defaultdict(list)
        for i,x in enumerate(xs):groups[x%buckets].append(((x//buckets%prime)%slots,i))
        if all(len({h for h,i in group})==len(group) for group in groups.values()):break
    else:raise ValueError('no second hash')
    offsets=[0]*buckets;ids=[-1]*slots
    for j,group in sorted(groups.items(),key=lambda t:-len(t[1])):
        for d in range(slots):
            if all(ids[(h+d)%slots]<0 for h,i in group):break
        else:raise ValueError('no displacement')
        offsets[j]=d
        for h,i in group:ids[(h+d)%slots]=i
    def pack(v,w):return sum(max(0,x)<<(w*j) for j,x in enumerate(v))
    assert all(ids[((x//buckets%prime)+offsets[x%buckets])%slots]==i for i,x in enumerate(xs))
    return f'def registryPosition (x : Nat) :=\n  let delta := packedRow {hex(pack(offsets,14))} 14 (x%{buckets})\n  packedRow {hex(pack(ids,13))} 13 ((x/{buckets}%{prime}+delta)%{slots})\n'

def main():
    xs=seeds();assert xs==sorted(set(xs)) and len(xs)==5628
    s='import Registry\nimport Graph5\n'+pre+perfect_hash(xs);parts=[]
    for i in range(0,len(xs),32):
        val=sum(x<<(243*j) for j,x in enumerate(xs[i:i+32]));s+=f'private def masksAt{i} : Nat := {hex(val)}\n';parts.append((i,f'packedRow masksAt{i} 243 (i-{i})'))
    term=split_tree(parts,lambda k,l,r:f'if i<{k} then {l} else {r}')
    s+=f'def maskFourteenAt (i : Nat) : Nat := {term}\ndef reg14 : Registry := ⟨5628,registryPosition,maskFourteenAt⟩\nend TernaryEdit35\n'
    Path('FourteenRegistry.lean').write_text(s)
    tags=['01','12'];out={j:[] for j in tags}
    for off in range(0,len(xs),36):
        size=min(36,len(xs)-off);mod=f'FourteenRename{off:04}';s='import FourteenRegistry\n'+pre
        for tag in tags:
            pred=f'(fun i => reg14.has (renameMask 5 {tag[0]} {tag[1]} (reg14.entry i)))';nm=f'rename{tag}At{off}'
            s+=f'theorem {nm} : OnRange (fun i => {pred} i =true) {off} {off+size} :=\n  rangeTest_sound (P := {pred}) (l := {off}) (count := {size}) (by decide)\n'
            out[tag].append(nm)
        Path(mod+'.lean').write_text(s+'end TernaryEdit35\n')
    def join(names):
        if len(names)==1:return names[0]
        h=len(names)//2;return '(range_join '+join(names[:h])+' '+join(names[h:])+')'
    s=''.join(f'import FourteenRename{off:04}\n' for off in range(0,len(xs),36))+pre
    for tag in tags:
        s+=f'theorem closedFourteen{tag} : ∀ m ∈ reg14.entries, renameMask 5 {tag[0]} {tag[1]} m ∈ reg14.entries := registry_closed {join(out[tag])}\n'
    Path('FourteenClosure.lean').write_text(s+'end TernaryEdit35\n')
    return xs
if __name__=='__main__':main()
