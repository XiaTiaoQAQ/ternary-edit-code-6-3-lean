import PatternCatalog

namespace TernaryEdit35

def Listed (catalog : List Nat) (selected : Nat) : Prop :=
  ∃ b ∈ catalog, b &&& selected = b

def Classified (g : Nat → Nat) (catalog : List Nat) (s p : Nat) (qs : List Quota) : Prop :=
  ∀ C, Packing g C → Inside p C → Meets qs C → Listed catalog (s ||| asMask C)

theorem listed_grow {f s t : Nat} (h : f &&& s = f) : f &&& (s ||| t) = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hb := congrArg (fun z : Nat => z.testBit i) h
  simp only [Nat.testBit_and] at hb
  cases x : f.testBit i <;> cases y : s.testBit i <;> simp [x,y,Nat.testBit_and,Nat.testBit_or] at hb ⊢

theorem classified_split {g : Nat → Nat} {cat : List Nat} {s p v : Nat} {qs : List Quota}
    (skip : Classified g cat s (without p (1<<<v)) qs)
    (take : Classified g cat (s ||| (1<<<v)) (without p (g v)) (consume qs v)) :
    Classified g cat s p qs := by
  intro C hp hin hm
  by_cases mem : v ∈ C
  · have hi' : Inside (without p (g v)) (C.erase v) := by
      intro i hx
      have hi := List.mem_of_mem_erase hx
      have ne : v ≠ i := fun e => hp.nodup.not_mem_erase (e ▸ hx)
      simp [without_testBit,hin i hi,hp.compatible v mem i hi ne]
    have hh := take _ (hp.erase _) hi' (consume_meets mem hm)
    rw [asMask_erase mem,← Nat.or_assoc]
    exact hh
  · apply skip C hp _ hm
    intro i hi
    have ne : v ≠ i := fun e => mem (e ▸ hi)
    simp [without_testBit,Nat.one_shiftLeft,Nat.testBit_two_pow,ne,hin i hi]

theorem classified_empty {g : Nat → Nat} {cat : List Nat} {s p m k : Nat} {qs : List Quota}
    (e : p &&& m = 0) : Classified g cat s p ((m,k+1)::qs) :=
  fun C hp hin hm => (empty_quota e C hp hin hm).elim

theorem classified_drop {g : Nat → Nat} {cat : List Nat} {s p m : Nat} {qs : List Quota}
    (h : Classified g cat s p qs) : Classified g cat s p ((m,0)::qs) :=
  fun C hp hin hm => h C hp hin (fun q hh => hm q (.tail _ hh))

/-- The catalogue is only consulted at a successful terminal search node. -/
def classify (g pick : Nat → Nat) (catalog : List Nat) : Nat → Nat → Nat → List Quota → Bool
  | 0, _, _, _ => false
  | _+1, s, _, [] => catalog.any (fun b => b &&& s == b)
  | f+1, s, p, (_,0)::qs => classify g pick catalog f s p qs
  | f+1, s, p, (m,k+1)::qs =>
    let a := p &&& m
    if a == 0 then true else
    let v := pick a
    let goals := (m,k+1)::qs
    classify g pick catalog f s (without p (1 <<< v)) goals &&
      classify g pick catalog f (s ||| (1 <<< v)) (without p (g v)) (consume goals v)

theorem classify_sound (g pick : Nat → Nat) (cat : List Nat) (f s p : Nat) (qs : List Quota)
    (h : classify g pick cat f s p qs = true) : Classified g cat s p qs := by
  induction f generalizing s p qs with
  | zero => simp [classify] at h
  | succ f ih =>
    cases qs with
    | nil =>
      obtain ⟨b,hm,hc⟩ := List.any_eq_true.mp h
      intro C _ _ _
      exact ⟨b,hm,listed_grow (beq_iff_eq.mp hc)⟩
    | cons q qs =>
      obtain ⟨m,k⟩ := q
      cases k with
      | zero => exact classified_drop (ih _ _ _ h)
      | succ k =>
        by_cases hz : p &&& m = 0
        · exact classified_empty hz
        · simp only [classify,beq_iff_eq,hz,if_false,Bool.and_eq_true] at h
          exact classified_split (ih _ _ _ h.1) (ih _ _ _ h.2)

end TernaryEdit35
