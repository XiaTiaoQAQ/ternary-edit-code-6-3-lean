from pathlib import Path
from functools import lru_cache
from make_tables import graph
from make_packed_db import pre
G=graph(4);full=(1<<81)-1
@lru_cache(50000)
def nodes(p,k):
 if not k or not p:return 1
 b=p&-p;v=b.bit_length()-1;return 1+nodes(p^b,k)+nodes(p&~G[v],k-1)

def compile_plan():
 front=[];joins=[]
 def visit(s,p,k):
  stmt=f'Classified row4 family4.entries {hex(s)} {hex(p)} [({hex(full)},{k})]'
  if nodes(p,k)<=700:
   name=f'CellSearchL{len(front)}';front.append(f'theorem {name} : {stmt} := scanRegistry_sound row4 pick4 family4 85 _ _ _ (by decide)\n');return name
  b=p&-p;v=b.bit_length()-1;l=visit(s,p^b,k);r=visit(s|b,p&~G[v],k-1);nm=f'CellSearchJ{len(joins)}'
  joins.append(f'theorem {nm} : {stmt} := classified_split (v := {v}) {l} {r}\n');return nm
 root=visit(0,full,4);mods=[]
 for j in range(0,len(front),6):
  m=f'CompleteCellPart{j//6:03}';mods.append(m);Path(m+'.lean').write_text('import FourFamilyBase\n'+pre+'\n'.join(front[j:j+6])+'end TernaryEdit35\n')
 s=''.join('import '+m+'\n' for m in mods)+pre+'\n'.join(joins)+f'theorem fourRegisterComplete : Classified row4 family4.entries 0 (fullMask 4) [(fullMask 4,4)] := {root}\nend TernaryEdit35\n';Path('CompleteCellFour.lean').write_text(s)
 print('nodes',nodes(full,4),'shards',len(mods),flush=True)
 for c in range(9):
  q=f'(fun i => cellGraph row6 {c} i == row4 i)';s='import Graph4\nimport Graph6\nimport CellModel\nimport Registry\n'+pre+f'theorem cellRowRelation{c} : OnRange (fun i => {q} i=true) 0 81 := rangeTest_sound (l := 0) (count := 81) (by decide)\nend TernaryEdit35\n';Path(f'InsideCell{c}.lean').write_text(s)
 s=''.join(f'import InsideCell{c}\n' for c in range(9))+pre+'theorem cell_row4 (c : Cell) (i : Nat) (hi : i<81) : cellGraph row6 c i = row4 i := by\n  apply beq_iff_eq.mp\n  obtain ⟨c,hc⟩ := c\n  have cases : '+' ∨ '.join(f'c={c}' for c in range(9))+' := by omega\n  rcases cases with '+' | '.join('rfl' for _ in range(9))+'\n'+''.join(f'  · exact cellRowRelation{c} i (Nat.zero_le _) hi\n' for c in range(9))+'end TernaryEdit35\n';Path('LocalFourGraph.lean').write_text(s)
if __name__=='__main__':compile_plan()
