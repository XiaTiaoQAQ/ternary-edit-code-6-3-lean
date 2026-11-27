from pathlib import Path
from make_packed_db import pre
ops=[]
for k in range(7):
    low=1<<k;high=128*low
    a=sum(1<<j for j in range(16384) if (j&low) and not (j&high));b=sum(1<<j for j in range(16384) if (j&high) and not(j&low));ops.append((a,b,high-low))
s='import MatrixLookup\n'+pre+'def transposeMoves : List Exchange := [\n'+',\n'.join(f'  ⟨{hex(a)},{hex(b)},{shift}⟩' for a,b,shift in ops)+']\nend TernaryEdit35\n';Path('TransposeMoves.lean').write_text(s)
mods=[]
for l in range(0,128,8):
    mod=f'TransposePart{l:03}';mods.append(mod)
    s='import TransposeMoves\n'+pre+f'theorem transposed{l} (i : Nat) (lo : {l}≤i) (hi : i<{l+8}) (j : Fin 128) :\n    readIndex transposeMoves (128*j.val+i) = some (128*i+j.val) := by\n  let a : Fin 8 := ⟨i-{l}, by omega⟩\n  have hh := (by decide : ∀ u : Fin 8, ∀ v : Fin 128, readIndex transposeMoves (128*v.val+({l}+u.val))=some (128*({l}+u.val)+v.val)) a j\n  have e : {l}+a.val=i := by dsimp [a]; omega\n  rwa [e] at hh\nend TernaryEdit35\n';Path(mod+'.lean').write_text(s)
s=''.join('import '+m+'\n' for m in mods)+pre+'theorem transposed128 (i j : Fin 128) : readIndex transposeMoves (128*j.val+i.val)=some (128*i.val+j.val) := by\n'
def step(ls,indent):
    if len(ls)==1:return indent+f'exact transposed{ls[0]} i.val (by omega) (by omega) j\n'
    k=len(ls)//2;d=ls[k];return indent+f'by_cases h{d} : i.val < {d}\n'+indent+'·\n'+step(ls[:k],indent+'  ')+indent+'·\n'+step(ls[k:],indent+'  ')
s+=step(list(range(0,128,8)),'  ')+'end TernaryEdit35\n';Path('Transpose128.lean').write_text(s)
