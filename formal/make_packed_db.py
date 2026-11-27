"""Generate a shared checked table of ternary Hamming and insertion anticodes."""
from pathlib import Path
from itertools import combinations
from make_tables import split_tree

def members(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit

def dictionary():
    cl={1<<v for v in range(729)}
    for v in range(729):
        ds=[v//3**j%3 for j in range(6)]
        cl.add(sum(1<<u for u in {v+(s-ds[j])*3**j for s in range(3) for j in range(6)}))
        for i,j in combinations(range(6),2):
            if ds[i] or ds[j]: continue
            cl.add(sum(1<<(v+s*3**i+t*3**j) for s in range(3) for t in range(3)))
    for v in range(243):
        cl.add(sum(1<<u for u in {(v%3**i)+3**i*s+3**(i+1)*(v//3**i) for s in range(3) for i in range(6)}))
    return sorted(cl)

pre='namespace TernaryEdit35\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 100000\n'
root=Path('.')
def setup():
    moves=[];n=31;gap=32
    for e in reversed(range(10)):
        sz=1<<e
        keep=sum(((1<<sz)-1)<<(i*gap) for i in range(0,1024,2*sz))
        moves.insert(0,(keep,(gap-1)*sz))
    units=sum(1<<(gap*j) for j in range(729))
    s='import WideCover\nimport Graph6\n'+pre+f'def packedUnits : Nat := {hex(units)}\ndef laneMoves : List MoveBits := [\n'+',\n'.join(f'  ⟨{hex(m)},{k}⟩' for m,k in moves)+']\n'
    s+='theorem packedUnits_ok : numeral (2^32) (fun _ => 1) 0 729 = packedUnits := by decide\n'
    s+='theorem laneMoves_route (i : Nat) (hi : i<729) : originalBit laneMoves (32*i) = some i :=\n  (by decide : ∀ j : Fin 729, originalBit laneMoves (32*j.val) = some j.val) ⟨i,hi⟩\n'
    s+='theorem packedUnits_marks (i : Nat) (hi : i<729) : packedUnits.testBit (32*i)=true :=\n  (by decide : ∀ j : Fin 729, packedUnits.testBit (32*j.val)=true) ⟨i,hi⟩\n'
    s+='abbrev PackedBucket := {value : Nat // PackedLimit row6 (2^32) 729 value 1}\nend TernaryEdit35\n'
    (root/'LaneMap.lean').write_text(s)

def atoms():
    masks=dictionary();parts=[];stride=32
    for o in range(0,len(masks),stride):
        mod=f'BucketGroup{o:04}';s='import LaneMap\n'+pre
        for j,b in enumerate(masks[o:o+stride],o):
            xs=list(members(b));value=sum(1<<(32*i) for i in xs)
            s+=f'private def atom{j} : PackedBucket :=\n  ⟨{hex(value)}, packed_bucket (xs := {xs}) (b := {hex(b)}) (validTerm_bucket (t := ⟨{hex(b)},0,{xs}⟩) (by decide)) (by decide) (by decide) (by decide) (by decide)⟩\n'
        data=[(j,f'atom{j}') for j in range(o,min(o+stride,len(masks)))]
        term=split_tree(data,lambda k,l,r:f'if i<{k} then {l} else {r}')
        s+=f'def bucketGroup{o} (i : Nat) : PackedBucket := {term}\nend TernaryEdit35\n'
        (root/(mod+'.lean')).write_text(s);parts.append((o,mod))
    s=''.join('import '+m+'\n' for _,m in parts)+pre
    term=split_tree([(o,f'bucketGroup{o} i') for o,_ in parts],lambda k,l,r:f'if i<{k} then {l} else {r}')
    s+=f'def checkedBucket (i : Nat) : PackedBucket := {term}\ndef lookupBucket (i : Nat) : Nat := (checkedBucket i).val\n'
    s+='''theorem packed_leaf {p k d value cost : Nat} (ts : List (Nat × Nat))
    (ev : charge lookupBucket ts=value) (ec : totalCost ts=cost)
    (prec : cost<2^31) (den : d≤2^31) (cap : cost<d*(k+1)) (sz : p<2^729)
    (hit : wideCoverOK laneMoves p value packedUnits d 31=true) : AtMost row6 p k := by
  have hh := integral_dual lookupBucket (fun i => (checkedBucket i).property) ts
  rw [ev,ec] at hh
  exact wide_cover_bound laneMoves laneMoves_route packedUnits_ok packedUnits_marks hh prec den cap sz hit
end TernaryEdit35
'''
    (root/'PackedDB.lean').write_text(s)
    print(len(masks),'buckets',len(parts),'modules')
if __name__=='__main__':setup();atoms()
