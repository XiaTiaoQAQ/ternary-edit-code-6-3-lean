from pathlib import Path
from make_packed_db import pre
from make_tables import graph,split_tree
g=graph(6);s='import CrossRows\n'+pre
for a,b in [(0,1),(0,2),(1,2)]:
    tag=f'{a}{b}';vals=[]
    for v in range(243):
        m=sum(1<<j for j in range(243) if g[3*v+a]>>(3*j+b)&1);vals.append((v,hex(m)))
    s+=f'def cross{tag} (v : Nat) := if v<243 then '+split_tree(vals,lambda k,l,r:f'if v<{k} then {l} else {r}')+f' else interRow {a} {b} v\n'
    s+=f'theorem cross{tag}_eq (v : Nat) : cross{tag} v=interRow {a} {b} v := by\n  by_cases h : v<243\n  · exact (by decide : ∀ j : Fin 243, cross{tag} j.val=interRow {a} {b} j.val) ⟨v,h⟩\n  · simp [cross{tag},h]\n'
Path('CrossData.lean').write_text(s+'end TernaryEdit35\n')
