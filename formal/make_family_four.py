"""Build the length-four pattern registry and its transposed incidence table for cell size four."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
from make_tables import graph,split_tree
from make_packed_db import pre,members

def family():
    G=graph(4);m=(1<<81)-1
    def dfs(p,k,s):
        if k==0:yield s;return
        while p.bit_count()>=k:
            b=p&-p;p-=b;yield from dfs(p&~G[b.bit_length()-1],k-1,s|b)
    return sorted(dfs(m,4,0))

def hashed(xs):
    n=len(xs);nb=11213;S=65536
    for q in (104729,524287,2147483647,1073741827,982451653,4294967291,99961,49999):
        groups=defaultdict(list)
        for i,x in enumerate(xs):groups[x%nb].append(((x//nb%q)%S,i))
        if all(len({j for j,_ in z})==len(z) for z in groups.values()):break
    else:raise RuntimeError('hash collision')
    offsets=[0]*nb;targets=[-1]*S
    for j,z in sorted(groups.items(),key=lambda t:-len(t[1])):
        for d in range(S):
            if all(targets[(h+d)%S]<0 for h,i in z):break
        else:raise RuntimeError('hash table full')
        offsets[j]=d
        for h,i in z:targets[(h+d)%S]=i
    assert all(targets[((x//nb%q)+offsets[x%nb])%S]==i for i,x in enumerate(xs))
    def table(name,ls,bits):
        # Slabs bound the cost of extracting a small field regardless of machine word size.
        parts=[];code=''
        for l in range(0,len(ls),512):
            v=sum(max(0,n)<<(bits*t) for t,n in enumerate(ls[l:l+512]));code+=f'private def {name}V{l} : Nat := {hex(v)}\n';parts.append((l,f'packedRow {name}V{l} {bits} (i-{l})'))
        code+=f'private def {name} (i : Nat) := '+split_tree(parts,lambda k,a,b:f'if i<{k} then {a} else {b}')+'\n';return code
    return table('cellOffsets',offsets,16)+table('cellHashes',targets,15)+f'def cellHash (x : Nat) := cellHashes ((x/{nb}%{q}+cellOffsets (x%{nb}))%{S})\n'

def lookup(s,name,values,formal='Nat'):
    pts=[]
    for i,x in enumerate(values):
        s+=f'private def {name}At{i} : {formal} := {hex(x)}\n';pts.append((i,f'{name}At{i}'))
    return s+f'def {name} (i : Nat) : {formal} := '+split_tree(pts,lambda k,a,b:f'if i<{k} then {a} else {b}')+'\n'

def build():
    xs=family();assert len(xs)==19356
    s='import Transpose128\nimport Graph4\n'+pre+hashed(xs)
    blocks=[sum(x<<(128*j) for j,x in enumerate(xs[k:k+128])) for k in range(0,len(xs),128)]
    s=lookup(s,'cellPatternBlock',blocks)
    inc=[sum(1<<i for i,x in enumerate(xs) if x>>u&1) for u in range(81)]
    s=lookup(s,'cellOccurs',inc)
    packedWords=[sum(v<<(7*k) for k,v in enumerate(members(x))) for x in xs]
    chunks=[sum(x<<(28*j) for j,x in enumerate(packedWords[k:k+128])) for k in range(0,len(xs),128)]
    s=lookup(s,'cellWordSlab',chunks)
    s+='''def family4 : Registry := ⟨19356,cellHash,patternAt cellPatternBlock⟩
def fourMemberList (i : Nat) := let t := packedRow (cellWordSlab (i/128)) 28 (i%128)
  [packedRow t 7 0, packedRow t 7 1, packedRow t 7 2, packedRow t 7 3]
def occurrenceChecks (b : Nat) := (List.range 81).all (fun u =>
    packedRow (cellOccurs u) 128 b == packedRow (transposeWith transposeMoves (cellPatternBlock b)) 128 u)
def memberCheck (i : Nat) := asMask (fourMemberList i) == family4.entry i
end TernaryEdit35
''';Path('FourFamilyBase.lean').write_text(s)
    proof=[];mproof=[];mods=[]
    for l in range(0,len(blocks),4):
        mod=f'FourIndex{l:03}';mods.append(mod);s='import FourFamilyBase\n'+pre
        n=min(4,len(blocks)-l);top=128*l;cnt=min(512,len(xs)-top)
        s+=f'theorem cellBitsAt{l} : OnRange (fun i => occurrenceChecks i=true) {l} {l+n} := rangeTest_sound (l := {l}) (count := {n}) (by decide)\n'
        s+=f'theorem cellWordsAt{l} : OnRange (fun i => memberCheck i=true) {top} {top+cnt} := rangeTest_sound (l := {top}) (count := {cnt}) (by decide)\n'
        Path(mod+'.lean').write_text(s+'end TernaryEdit35\n');proof.append(f'cellBitsAt{l}');mproof.append(f'cellWordsAt{l}')
    def join(arr):
        if len(arr)==1:return arr[0]
        k=len(arr)//2;return f'(range_join {join(arr[:k])} {join(arr[k:])})'
    s=''.join('import '+m+'\n' for m in mods)+pre+f'theorem allCellIncidence : OnRange (fun b => occurrenceChecks b=true) 0 {len(blocks)} := {join(proof)}\ntheorem allFourWords : OnRange (fun i => memberCheck i=true) 0 {len(xs)} := {join(mproof)}\n'
    s+='''theorem cell_occurs_iff {u i : Nat} (hu : u<81) (hi : i<19356) :
    (cellOccurs u).testBit i = (family4.entry i).testBit u := by
  apply incidence_from_blocks transposeMoves transposed128 cellPatternBlock cellOccurs hi (by omega)
  intro b hb
  have h := allCellIncidence b (Nat.zero_le _) (by omega)
  exact beq_iff_eq.mp (List.all_eq_true.mp h u (List.mem_range.mpr hu))
theorem four_members {i v : Nat} (hi : i<19356) (hv : v∈fourMemberList i) :
    (family4.entry i).testBit v=true := by
  have h := beq_iff_eq.mp (allFourWords i (Nat.zero_le _) hi)
  rw [←h]; exact (asMask_bit _ _).mpr hv
end TernaryEdit35
''';Path('FourFamilyInc.lean').write_text(s)
if __name__=='__main__':build()
