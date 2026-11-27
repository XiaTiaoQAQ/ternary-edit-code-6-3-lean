import CoverProof
import CatalogueLogic

namespace TernaryEdit35

theorem singleton_extension {g : Nat → Nat} {v t : Nat} (one : AtMost g t 1)
    (clash : ∀ i, t.testBit i=true → (g v).testBit i=true) : AtMost g ((1<<<v) ||| t) 1 := by
  intro C hc inside
  have other {i : Nat} (hi : i∈C) (ne : v≠i) : t.testBit i=true := by
    have h := inside _ hi
    simpa [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ne] using h
  by_cases hv : v∈C
  · have impossible {i : Nat} (h : i∈C.erase v) : False := by
      have present := List.mem_of_mem_erase h
      have ne : v≠i := fun e => hc.nodup.not_mem_erase (e ▸ h)
      have yes := clash i (other present ne)
      rw [hc.compatible v hv i present ne] at yes
      contradiction
    have e : C.erase v=[] := by
      cases eq : C.erase v with
      | nil => rfl
      | cons a l => exact (impossible (i := a) (eq ▸ List.Mem.head _)).elim
    have n := List.length_erase_of_mem hv
    rw [e] at n
    simp at n
    omega
  · exact one C hc (fun i hi => other hi (fun e => hv (e ▸ hi)))

def oneColor (g choose : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1,p =>
    if p=0 then 0 else
      let v := choose p
      if p.testBit v then
        (1 <<< v) ||| oneColor g choose f (without (p &&& g v) (1 <<< v))
      else 0

theorem one_color_valid (g choose : Nat → Nat) (f p : Nat) :
    AtMost g (oneColor g choose f p) 1 ∧
    (∀ i, (oneColor g choose f p).testBit i=true → p.testBit i=true) := by
  have zero : AtMost g 0 1 := fun C h inside => Nat.le_trans (empty_bound g C h inside) (by decide)
  induction f generalizing p with
  | zero => exact ⟨zero,by simp [oneColor]⟩
  | succ f ih =>
    simp only [oneColor]
    split
    · exact ⟨zero,by simp⟩
    · split
      next on =>
        let v := choose p
        let u := without (p &&& g v) (1 <<< v)
        obtain ⟨one,sub⟩ := ih u
        have back {i : Nat} (h : (oneColor g choose f u).testBit i=true) :
            p.testBit i=true ∧ (g v).testBit i=true := by
          have h' := sub i h
          simp only [u,without_testBit,Nat.testBit_and,Bool.and_eq_true] at h'
          exact h'.1
        refine ⟨singleton_extension one (fun _ h => (back h).2),?_⟩
        intro i h
        simp only [Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with hv | ht
        · have eq : choose p=i := by simpa [Nat.one_shiftLeft,Nat.testBit_two_pow] using hv
          exact eq ▸ on
        · exact (back ht).1
      next => exact ⟨zero,by simp⟩

def colored (g pick : Nat → Nat) (fuel : Nat) : Nat → Nat → Bool
  | 0,p => p==0
  | k+1,p => if p=0 then true else colored g pick fuel k (without p (oneColor g pick fuel p))

theorem colored_bound (g pick : Nat → Nat) (fuel k p : Nat) (h : colored g pick fuel k p=true) :
    AtMost g p k := by
  induction k generalizing p with
  | zero =>
    have eq : p=0 := by simpa [colored] using h
    exact eq ▸ empty_bound g
  | succ k ih =>
    by_cases e : p=0
    · subst p
      exact fun C hc hi => Nat.le_trans (empty_bound g _ hc hi) (Nat.zero_le _)
    · have small := ih _ (by simpa [colored,e] using h)
      have one := (one_color_valid g pick fuel p).1
      have joined := union_bound small one
      intro C hp hin
      apply joined C hp (subset_inside _ hin)
      apply (sub_iff _ _).mpr
      intro i hbit
      cases b : (oneColor g pick fuel p).testBit i <;> simp [Nat.testBit_or,without_testBit,hbit,b]
end TernaryEdit35
