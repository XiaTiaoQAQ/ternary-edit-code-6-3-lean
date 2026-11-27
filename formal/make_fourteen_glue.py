from make_registry14 import seeds
from make_packed_db import pre
from pathlib import Path
from make_maxfive import ms

def balanced(names):
    if len(names)==1:return names[0]
    j=len(names)//2
    return f'(range_join {balanced(names[:j])} {balanced(names[j:])})'

def pin_ranges(raw):
    packs=[];step=64;count=len(raw)
    for begin in range(0,count,step):
        end=min(begin+step,count);mod=f'Bound14Range{begin:04}';packs.append(mod)
        s='import FourteenRegistry\n'+''.join(f'import PackFourteen{j:04}\n' for j in range(begin//4,(end+3)//4))+pre
        pieces=[]
        for l in range(begin,end,4):
            u=min(l+4,end);name=f'safeRange{l}';pieces.append(name)
            s+=f'private theorem {name} : OnRange (fun i => SeedBound (maskFourteenAt i)) {l} {u} := by\n  intro i a b\n  have e : '+ ' ∨ '.join(f'i={v}' for v in range(l,u))+' := by omega\n  rcases e with '+' | '.join('rfl' for _ in range(l,u))+'\n'
            for v in range(l,u):s+=f'  · exact certified14_{v}\n'
        s+=f'theorem safeSup{begin} : OnRange (fun i => SeedBound (maskFourteenAt i)) {begin} {end} := {balanced(pieces)}\nend TernaryEdit35\n';Path(mod+'.lean').write_text(s)
    s=''.join('import '+m+'\n' for m in packs)+pre+'''theorem bound_all_fourteen : ∀ m ∈ reg14.entries, SeedBound m := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
'''+f'  have all : OnRange (fun i => SeedBound (maskFourteenAt i)) 0 5628 := {balanced(["safeSup"+str(i) for i in range(0,count,step)])}\n  exact all i (Nat.zero_le _) (List.mem_range.mp hi)\nend TernaryEdit35\n'
    Path('BoundFourteenSeeds.lean').write_text(s)

def classification():
    cases=['743','662','653','644','554'];s=''.join(f'import Tab{x}\n' for x in cases)+'import FourteenClosure\nimport Case5\n'+pre+'''
theorem all_five_size_fourteen {C : List Word} (hc : Admissible 5 C) (size : C.length=14) :
    Listed reg14.entries (codeBits C) := by
  apply listed_sorted_suffices closedFourteen01 closedFourteen12 _ hc size
  intro D hd hsize h01 h12
  have sum := head_sum hd.lengths
  rw [hsize] at sum
  have max := head_bound length_four_upper hd 0
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph5_valid hd
'''
    for i,b in enumerate(ms):s+=f'  have c{i} := count_head_index (n := 4) {i} hd.lengths\n  rw [show headMask (4+1) {i} = {hex(b)} by decide] at c{i}\n'
    s+='  have h75 : ¬(7 ≤ headCount 0 D ∧ 5 ≤ headCount 1 D) := by\n    rintro ⟨h0,h1⟩\n    apply noSevenFive _ hp hin\n    intro q hq\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq\n    rcases hq with rfl | rfl\n'
    for i,k in enumerate([7,5]):s+=f'    · change {k} ≤ countIn {hex(ms[i])} _\n      rwa [c{i}]\n'
    s+='  have cases : '+' ∨\n        '.join('('+' ∧ '.join(f'headCount {j} D = {val}' for j,val in enumerate(tag))+')' for tag in cases)+' := by omega\n'
    s+='  rcases cases with '+' | '.join('a' for _ in cases)+'\n'
    for tag in cases:
        s+=f'  · have hh := classified{tag} _ hp hin (by\n      intro q hq\n      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq\n      rcases hq with rfl | rfl | rfl\n'
        for i,val in enumerate(tag):s+=f'      · change {val} ≤ countIn {hex(ms[i])} _\n        rw [c{i}]\n        omega'+(')\n' if i==2 else '\n')
        s+='    simpa [codeBits] using hh\n'
    Path('ClassifiedFourteen.lean').write_text(s+'\n#print axioms all_five_size_fourteen\nend TernaryEdit35\n')
if __name__=='__main__':pin_ranges(seeds());classification()
