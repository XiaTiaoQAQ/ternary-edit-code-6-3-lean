import TraceGrid
namespace TernaryEdit35
set_option maxHeartbeats 0

/-- A successful enumeration checks every live bit, even for a user-supplied index function. -/
def eachLow (pick : Nat → Nat) (test : Nat → Bool) : Nat → Nat → Bool
  | 0,p => p==0
  | f+1,p =>
    if p=0 then true else
    let rest := p &&& (p-1)
    let bit := p ^^^ rest
    let v := pick bit
    (bit == 1<<<v) && test v && eachLow pick test f rest

theorem eachLow_ok {pick : Nat → Nat} {test : Nat → Bool} (f p : Nat)
    (ok : eachLow pick test f p=true) {i : Nat} (on : p.testBit i=true) : test i=true := by
  induction f generalizing p with
  | zero =>
    have e : p=0 := beq_iff_eq.mp ok
    simp [e] at on
  | succ f ih =>
    have nz : p≠0 := by rintro rfl; simp at on
    simp only [eachLow,if_neg nz,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨bit,yes⟩,more⟩ := ok
    by_cases e : pick (p ^^^ (p &&& (p-1)))=i
    · simpa only [e] using yes
    · apply ih _ more
      have atBit := congrArg (fun k : Nat => k.testBit i) bit
      simp only [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,on,decide_eq_false e] at atBit
      cases b : (p &&& (p-1)).testBit i <;> simp [b] at *

def tightenDomains (r : Support) (c : Cell) (v : Nat) : List Domain → Option (List Domain)
  | [] => some []
  | d::rest =>
    let p := d.choices &&& r c v d.cell
    if p=0 then none else
      match tightenDomains r c v rest with
      | none => none
      | some qs => some (⟨d.cell,p⟩::qs)

theorem tighten_present {r : Support} {x : Cell → Nat} (hx : Composable r x)
    (c : Cell) (ds : List Domain) (hl : Live ds x) (other : ∀ d∈ds,c≠d.cell) :
    ∃ qs, tightenDomains r c (x c) ds=some qs ∧ Live qs x := by
  induction ds with
  | nil => exact ⟨[],rfl,by intro d hd;cases hd⟩
  | cons d ds ih =>
    have ht : (d.choices &&& r c (x c) d.cell).testBit (x d.cell)=true := by
      simp only [Nat.testBit_and,hl d (.head _),hx c d.cell (other d (.head _)),Bool.and_self]
    have nonzero : d.choices &&& r c (x c) d.cell ≠ 0 := by
      intro e; simp [e] at ht
    obtain ⟨qs,eq,live⟩ := ih (fun a ha => hl a (.tail _ ha)) (fun a ha => other a (.tail _ ha))
    refine ⟨⟨d.cell,d.choices &&& r c (x c) d.cell⟩::qs,by simp only [tightenDomains,if_neg nonzero,eq],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact ht
    · exact live u h

def fastGrid (r : Support) (pick : Nat → Nat) (index : List Domain → Nat)
    (cap : Nat) : Nat → List Domain → Bool
  | 0,_ => false
  | fuel+1,ds =>
    match ds[index ds]? with
    | none => false
    | some d =>
      let rest := ds.filter (fun x => x.cell != d.cell)
      eachLow pick (fun v => match tightenDomains r d.cell v rest with
        | none => true
        | some qs => fastGrid r pick index cap fuel qs) cap d.choices

theorem fastGrid_sound {r : Support} {pick : Nat → Nat} {index : List Domain → Nat}
    (cap f : Nat) (ds : List Domain) (ok : fastGrid r pick index cap f ds=true) :
    ∀ x, Composable r x → Live ds x → False := by
  induction f generalizing ds with
  | zero => contradiction
  | succ f ih =>
    intro x comp live
    cases eq : ds[index ds]? with
    | none => simp [fastGrid,eq] at ok
    | some d =>
      have mem := List.getElem?_mem eq
      let rest := ds.filter (fun u => u.cell != d.cell)
      have others : ∀ u∈rest,d.cell≠u.cell := by
        intro u hu
        exact Ne.symm (by simpa using (List.mem_filter.mp hu).2)
      obtain ⟨qs,next,hqs⟩ := tighten_present comp d.cell rest
        (fun u hu => live u (List.mem_filter.mp hu).1) others
      simp only [fastGrid,eq] at ok
      have branch := eachLow_ok cap d.choices ok (live d mem)
      change (match tightenDomains r d.cell (x d.cell) rest with
        | none => true
        | some ys => fastGrid r pick index cap f ys)=true at branch
      rw [next] at branch
      exact ih qs branch x comp hqs
#print axioms fastGrid_sound
end TernaryEdit35
