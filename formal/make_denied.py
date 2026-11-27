from pathlib import Path
from make_packed_db import pre
from make_tables import graph,split_tree
from make_family_four import family

def run():
    pats=family();inc=[sum(1<<j for j,x in enumerate(pats) if x>>u&1) for u in range(81)];G=graph(6);mods=[]
    def at(c,v):return c//3+3*v+243*(c%3)
    allData=[]
    for c in range(9):
        for d in range(9):
            mod=f'VertexBans{c}{d}';mods.append(mod);s='import UniformSemantic\n'+pre;entries=[];data=[]
            for v in range(81):
                b=0;g=G[at(c,v)]
                for u in range(81):
                    if g>>at(d,u)&1:b|=inc[u]
                data.append(b);s+=f'private def b{c}_{d}_{v} : Nat := {hex(b)}\n';entries.append((v,f'b{c}_{d}_{v}'))
            allData.append(data)
            expr=split_tree(entries,lambda x,l,r:f'if v<{x} then {l} else {r}')
            s+=f'def bans{c}{d} (v : Nat) := {expr}\n'
            pred=f'(fun v => bans{c}{d} v == deniedByWord row6 uniformIncidence {c} v {d})'
            for v in range(0,81,9):s+=f'private theorem bands{c}{d}_{v} : OnRange (fun q => {pred} q=true) {v} {v+9} := rangeTest_sound (l := {v}) (count := 9) (by decide)\n'
            def combine(js):
                if len(js)==1:return f'bands{c}{d}_{js[0]}'
                mid=len(js)//2;return '(range_join '+combine(js[:mid])+' '+combine(js[mid:])+')'
            s+=f'theorem bans{c}{d}_eq (v : Nat) (h : v<81) : bans{c}{d} v = deniedByWord row6 uniformIncidence {c} v {d} := by\n  have all : OnRange (fun q => {pred} q=true) 0 81 := {combine(list(range(0,81,9)))}\n  exact beq_iff_eq.mp (all v (Nat.zero_le _) h)\nend TernaryEdit35\n';Path(mod+'.lean').write_text(s)
    with Path('vertex-ban-pool.bin').open('wb') as raw:
        for pair in allData:
            for v in pair:raw.write(v.to_bytes((len(pats)+7)//8,'little'))
    s=''.join('import '+m+'\n' for m in mods)+pre
    s+='def allVertexBans (c : Cell) (v : Nat) (d : Cell) := '+split_tree([(i,f'bans{i//9}{i%9} v') for i in range(81)],lambda k,l,r:f'if 9*c.val+d.val<{k} then {l} else {r}')+'\n'
    s+='theorem allBans_eq (c : Cell) (v : Nat) (d : Cell) (hv : v<81) : allVertexBans c v d = deniedByWord row6 uniformIncidence c v d := by\n  obtain ⟨c,cl⟩ := c\n  obtain ⟨d,dl⟩ := d\n'
    for letter in ['c','d']:s+=f'  have eq{letter} : '+' ∨ '.join(f'{letter}={i}' for i in range(9))+' := by omega\n'
    s+='  rcases eqc with '+' | '.join('rfl' for _ in range(9))+' <;> rcases eqd with '+' | '.join('rfl' for _ in range(9))+'\n'
    for c in range(9):
        for d in range(9):s+=f'  · exact bans{c}{d}_eq v hv\n'
    s+='def uniformSupport := packedSupport uniformRegistry (fun _ => fourMemberList) allVertexBans\nend TernaryEdit35\n';Path('VertexBans.lean').write_text(s)
if __name__=='__main__':run()
