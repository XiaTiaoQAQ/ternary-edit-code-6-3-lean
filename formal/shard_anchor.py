from pathlib import Path
import json
from make_packed_db import pre
p=json.loads(Path('grid-anchor-cases.json').read_text());D={i:(cost,ds) for i,cost,ds in p['summaries']};nodes=p['nodes'];leaves=[];joins=[]

def literal(ds):return '['+', '.join(f'⟨{c},{mask}⟩' for c,mask in ds)+']'
def work(i):
    cost,ds=D[i];ix,kids=nodes[i];c,m=ds[ix];name='anchorNo'+str(i);dom='anchorD'+str(i);defs=f'def {dom} : List Domain := {literal(ds)}\n';claim=f'theorem {name} : GridImpossible uniformSupport {dom} := '
    if cost<380:
        leaves.append((i,defs+claim+f'walkGrid_sound uniformSupport fastPatternPick anchorNodes 19356 9 {i} {dom} (by decide)\n'))
    else:
        for _,k in kids: work(k)
        vals=[v for v,_ in kids];mask=sum(1<<v for v in vals)
        stmt=defs+claim+f'by\n  apply grid_branch (pos := {ix}) (c := {c}) (p := {m}) (keep := {hex(mask)}) (by rfl) {vals} (by decide) fastPatternPick 19356 (by decide)\n'
        if not kids:stmt+='  simp\n'
        else:
            stmt+='  intro v h\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with '+' | '.join('rfl' for _ in kids)+'\n'
            for _,k in kids:stmt+=f'  · exact anchorNo{k}\n'
        joins.append((i,stmt))
    return name
work(0);files=[]
for j in range(0,len(leaves),3):
    mod=f'AnchorChunk{j//3:03}';files.append(mod);Path(mod+'.lean').write_text('import GridAllHints\nimport GridBranches\n'+pre+'\n'.join(s for _,s in leaves[j:j+3])+'end TernaryEdit35\n')
for off in range(0,len(joins),10):
    mod=f'AnchorJoins{off//10:03}';header=('import AnchorJoins%03d\n'%(off//10-1)) if off else ''.join('import '+m+'\n' for m in files)
    Path(mod+'.lean').write_text(header+pre+'\n'.join(s for _,s in joins[off:off+10])+'end TernaryEdit35\n')
print('leaves',len(leaves),'joins',len(joins),'rootmodule',mod)
