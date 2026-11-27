import QuotaSearch

namespace TernaryEdit35

/-- Class counts are independent obligations when their masks are disjoint. -/
def Apart (a : Nat) (qs : List Quota) : Prop := ∀ q ∈ qs, a &&& q.1 = 0

theorem other_quotas {v a : Nat} {qs : List Quota} (hd : Apart a qs)
    (hv : a.testBit v = true) : consume qs v = qs := by
  have hx {q : Quota} (hq : q ∈ qs) : q.1.testBit v = false := by
    have eq := congrArg (fun z : Nat => z.testBit v) (hd q hq)
    simpa [Nat.testBit_and,hv] using eq
  unfold consume
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨m,k⟩ := q
    have hq := hx (List.Mem.head _)
    have ht := ih (fun q h => hd q (.tail _ h)) (fun h => hx (.tail _ h))
    simp [hq,ht]

theorem Excluded.restrict {g : Nat → Nat} {a b : Nat} {qs : List Quota}
    (h : Excluded g b qs) (hb : a &&& b = a) : Excluded g a qs :=
  fun C hp hi hm => h C hp (subset_inside hb hi) hm

/-- A local enumerator chooses k words from a single class. 'p' is the global
availability. 'a' is the subset still available to meet this class's demand.
The continuation is run on the residual availability and the chosen words. -/
def everyChoice (g pick : Nat → Nat) (next : Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | _+1, 0, _, p, chosen => next p chosen
  | f+1, k+1, a, p, chosen =>
    if a == 0 then true else
    let v := pick a
    if !(a.testBit v) then false else
    let a' := without a (1 <<< v)
    everyChoice g pick next f (k+1) a' p chosen &&
      everyChoice g pick next f k (without a' (g v)) (without p (g v)) (chosen ||| (1 <<< v))

theorem countIn_congr {m n : Nat} {C : List Nat}
    (eq : ∀ i ∈ C, m.testBit i = n.testBit i) : countIn m C = countIn n C := by
  unfold countIn
  congr 1
  exact List.filter_congr eq

/-- The remaining demands only concern words outside the class being enumerated.
When a branch accepts, the rest of a hypothetical code must still satisfy them. -/
theorem everyChoice_sound {g pick : Nat → Nat} (next : Nat → Nat → Bool)
    (f k a p chosen : Nat) (qs : List Quota) (hd : Apart a qs)
    (continuation : ∀ p' selected, next p' selected = true → Excluded g p' qs)
    (h : everyChoice g pick next f k a p chosen = true) :
    Excluded g p ((a,k)::qs) := by
  induction f generalizing k a p chosen with
  | zero => simp [everyChoice] at h
  | succ f ih =>
    cases k with
    | zero => exact drop_met (continuation p chosen h)
    | succ k =>
      by_cases e : a=0
      · subst a
        exact empty_quota (by simp)
      let v := pick a
      by_cases bv : a.testBit v = true
      · have both : everyChoice g pick next f (k+1) (without a (1<<<v)) p chosen = true ∧
            everyChoice g pick next f k (without (without a (1<<<v)) (g v)) (without p (g v)) (chosen ||| (1<<<v)) = true := by
          simpa only [everyChoice,beq_iff_eq,e,if_false,v,bv,Bool.not_true,Bool.false_eq_true,Bool.and_eq_true] using h
        have apart_sub (b : Nat) (hsub : ∀ i, b.testBit i = true → a.testBit i = true) : Apart b qs := by
          intro q hq
          apply Nat.eq_of_testBit_eq
          intro i
          have eq := congrArg (fun z : Nat => z.testBit i) (hd q hq)
          simp only [Nat.testBit_and,Nat.zero_testBit] at eq ⊢
          cases he : b.testBit i with
          | false => simp
          | true => simpa [hsub i he] using eq
        have dskip := apart_sub (without a (1<<<v)) (by intro i hi; simp only [without_testBit,Bool.and_eq_true] at hi; exact hi.1)
        have dtake := apart_sub (without (without a (1<<<v)) (g v)) (by
          intro i hi; simp only [without_testBit,Bool.and_eq_true] at hi; exact hi.1.1)
        have skip := ih _ _ _ _ dskip both.1
        have take := ih _ _ _ _ dtake both.2
        intro C hp hin mh
        have first := mh (a,k+1) (.head _)
        have rest : Meets qs C := fun q hh => mh q (.tail _ hh)
        by_cases mem : v ∈ C
        · have er := hp.erase v
          have hi' : Inside (without p (g v)) (C.erase v) := by
            intro i hi
            have mem' := List.mem_of_mem_erase hi
            have ne : v ≠ i := fun e => hp.nodup.not_mem_erase (e ▸ hi)
            simp [without_testBit,hin i mem',hp.compatible v mem i mem' ne]
          have cEq : countIn (without (without a (1<<<v)) (g v)) (C.erase v) = countIn a (C.erase v) := by
            apply countIn_congr
            intro i hi
            have mem' := List.mem_of_mem_erase hi
            have ne : v ≠ i := fun e => hp.nodup.not_mem_erase (e ▸ hi)
            simp [without_testBit,Nat.one_shiftLeft,Nat.testBit_two_pow,ne,hp.compatible v mem i mem' ne]
          apply take _ er hi'
          intro q hq
          rcases List.mem_cons.mp hq with rfl | tail
          · change k ≤ countIn _ _
            rw [cEq]
            change k+1 ≤ countIn a C at first
            rw [countIn_erase mem a] at first
            simp only [bv,if_true] at first
            omega
          · have hr := consume_meets mem rest
            rw [other_quotas hd bv] at hr
            exact hr q tail
        · apply skip C hp hin
          intro q hq
          rcases List.mem_cons.mp hq with rfl | tail
          · change k+1 ≤ countIn _ _
            rw [countIn_congr (n := a) (by
              intro i hi
              have ne : v ≠ i := fun e => mem (e ▸ hi)
              simp [without_testBit,Nat.one_shiftLeft,Nat.testBit_two_pow,ne])]
            exact first
          · exact rest q tail
      · have hf : a.testBit v = false := Bool.eq_false_iff.mpr bv
        simp only [everyChoice,beq_iff_eq,e,if_false,v,hf,Bool.not_false,if_true,Bool.false_eq_true] at h

end TernaryEdit35
