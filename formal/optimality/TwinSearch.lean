import GreedyColor
import PatternSearch

namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The part of a candidate set left after covering it with at most k conflicting classes. -/
def colorRemainder (g pick : Nat → Nat) (fuel : Nat) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => if p=0 then 0 else
    colorRemainder g pick fuel k (without p (oneColor g pick fuel p))

theorem covered_remainder (g pick : Nat → Nat) (fuel k p : Nat) :
    AtMost g (without p (colorRemainder g pick fuel k p)) k := by
  induction k generalizing p with
  | zero =>
    have eq : without p p = 0 := by simp [without]
    simpa only [colorRemainder,eq] using empty_bound g
  | succ k ih =>
    by_cases zero : p=0
    · subst p
      intro C hc hi
      have clean : Inside 0 C := by simpa [colorRemainder,without] using hi
      exact Nat.le_trans (empty_bound g C hc clean) (Nat.zero_le _)
    · let c := oneColor g pick fuel p
      let rest := without p c
      let left := colorRemainder g pick fuel k rest
      have bound := union_bound (ih rest) (one_color_valid g pick fuel p).1
      intro C hc hi
      apply bound C hc
      intro i h
      have b := hi i h
      change (without p (colorRemainder g pick fuel (k+1) p)).testBit i=true at b
      simp only [colorRemainder,if_neg zero] at b
      change (without p left).testBit i=true at b
      change ((without rest left) ||| c).testBit i=true
      cases z : c.testBit i <;> simpa [Nat.testBit_or,without_testBit,rest,z] using b

theorem color_hits {g pick : Nat → Nat} {fuel k p : Nat} {C : List Nat}
    (hc : Packing g C) (hin : Inside p C) (need : k<C.length) :
    ∃ v∈C, (colorRemainder g pick fuel k p).testBit v=true := by
  apply Classical.byContradiction
  intro none
  have h := covered_remainder g pick fuel k p C hc (by
    intro v hv
    have off : (colorRemainder g pick fuel k p).testBit v=false :=
      Bool.eq_false_iff.mpr (fun on => none ⟨v,hv,on⟩)
    simp [without_testBit,hin v hv,off])
  omega

/-- Visit a possible first hit and drop previously considered choices from the pool. -/
def visitCandidates (pick : Nat → Nat) (branch : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,_ ,eligible => eligible==0
  | f+1,p,eligible =>
    if eligible=0 then true else
    let v := pick eligible
    let bit := 1<<<v
    branch v p && visitCandidates pick branch f (without p bit) (without eligible bit)

theorem visit_has_branch {pick : Nat → Nat} {branch : Nat → Nat → Bool} (fuel : Nat) {p eligible : Nat}
    (ok : visitCandidates pick branch fuel p eligible=true) {C : List Nat}
    (inside : Inside p C) (hit : ∃ v∈C, eligible.testBit v=true) :
    ∃ v∈C, ∃ q, Inside q C ∧ branch v q=true := by
  induction fuel generalizing p eligible with
  | zero =>
    have eq : eligible=0 := beq_iff_eq.mp ok
    obtain ⟨v,_,hv⟩ := hit
    simp [eq] at hv
  | succ fuel ih =>
    have nz : eligible≠0 := by
      rintro rfl
      obtain ⟨v,_,hv⟩ := hit
      simp at hv
    simp only [visitCandidates,if_neg nz,Bool.and_eq_true] at ok
    let v := pick eligible
    by_cases hv : v∈C
    · exact ⟨v,hv,p,inside,ok.1⟩
    · apply ih ok.2
      · intro u hu
        have ne : v≠u := fun e => hv (e ▸ hu)
        change (without p (1<<<v)).testBit u=true
        simp [without_testBit,inside u hu,Nat.one_shiftLeft,Nat.testBit_two_pow,ne]
      · obtain ⟨u,hu,he⟩ := hit
        have ne : v≠u := fun e => hv (e ▸ hu)
        refine ⟨u,hu,?_⟩
        change (without eligible (1<<<v)).testBit u=true
        simp [without_testBit,he,Nat.one_shiftLeft,Nat.testBit_two_pow,ne]

def capProbe (g pick : Nat → Nat) (maxClass : Nat) : Nat → Nat → Nat → Bool
  | 0,cap,p => colored g pick maxClass cap p
  | f+1,cap,p => if colored g pick maxClass cap p then true else
      match cap with
      | 0 => false
      | k+1 =>
        let v := pick p
        capProbe g pick maxClass f (k+1) (without p (1<<<v)) &&
          capProbe g pick maxClass f k (without p (g v))

theorem capProbe_sound {g pick : Nat → Nat} {maxClass : Nat} (f k p : Nat)
    (ok : capProbe g pick maxClass f k p=true) : AtMost g p k := by
  induction f generalizing k p with
  | zero => exact colored_bound _ _ _ _ _ ok
  | succ f ih =>
    by_cases fast : colored g pick maxClass k p=true
    · exact colored_bound _ _ _ _ _ fast
    · simp only [capProbe,fast,Bool.false_eq_true,if_false] at ok
      cases k with
      | zero => contradiction
      | succ k =>
        simp only [Bool.and_eq_true] at ok
        exact split_bound (ih _ _ ok.1) (ih _ _ ok.2)

def RowsApart (across : Nat → Nat) (B C : List Nat) :=
  ∀ i∈B, ∀ j∈C, (across i).testBit j=false

/-- Exhaustively choose k words in the first row, then bound the size of the other row. -/
def excludeTwin (g across pick : Nat → Nat) (cap : Nat) : Nat → Nat → Nat → Bool
  | 0,_,q => capProbe g pick 32 64 cap q
  | k+1,p,q =>
    let hits := colorRemainder g pick 32 k p
    visitCandidates pick (fun v s => excludeTwin g across pick cap k
      (without s (g v)) (without q (across v))) 243 p hits

theorem excludeTwin_sound {g across pick : Nat → Nat} (cap k p q : Nat)
    (ok : excludeTwin g across pick cap k p q=true) {B C : List Nat}
    (hb : Packing g B) (hc : Packing g C) (bin : Inside p B) (cin : Inside q C)
    (apart : RowsApart across B C) (large : k≤B.length) : C.length≤cap := by
  induction k generalizing p q B with
  | zero => exact capProbe_sound 64 cap q ok C hc cin
  | succ k ih =>
    have one := color_hits (g := g) (pick := pick) (fuel := 32) hb bin large
    simp only [excludeTwin] at ok
    obtain ⟨v,hv,s,bs,ok'⟩ := visit_has_branch (pick := pick) 243 ok bin one
    apply ih _ _ ok' (hb.erase v)
    · intro i hi
      have mem := List.mem_of_mem_erase hi
      have ne : v≠i := fun e => hb.nodup.not_mem_erase (e ▸ hi)
      simp [without_testBit,bs i mem,hb.compatible v hv i mem ne]
    · intro i hi
      simp [without_testBit,cin i hi,apart v hv i hi]
    · intro i hi
      exact apart i (List.mem_of_mem_erase hi)
    · rw [List.length_erase_of_mem hv]
      omega

#print axioms excludeTwin_sound
end TernaryEdit35
