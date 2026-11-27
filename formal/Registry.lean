import CatalogueLogic

namespace TernaryEdit35

/-- Registry lookup is an untrusted hint; its equality check identifies an actual mask. -/
structure Registry where
  size : Nat
  pos : Nat → Nat
  entry : Nat → Nat

def Registry.has (r : Registry) (s : Nat) : Bool :=
  decide (r.pos s < r.size) && (r.entry (r.pos s) == s)

def Registry.entries (r : Registry) := (List.range r.size).map r.entry

theorem Registry.found (r : Registry) (m : Nat) (h : r.has m=true) : m ∈ r.entries := by
  simp only [Registry.has,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr h.1,h.2⟩

def scanRegistry (g pick : Nat → Nat) (r : Registry) : Nat → Nat → Nat → List Quota → Bool
  | 0, _, _, _ => false
  | _+1, s, _, [] => r.has s
  | f+1, s, p, (_,0)::qs => scanRegistry g pick r f s p qs
  | f+1, s, p, (m,k+1)::qs =>
    let a := p &&& m
    if a == 0 then true else
    let v := pick a
    let goals := (m,k+1)::qs
    scanRegistry g pick r f s (without p (1 <<< v)) goals &&
      scanRegistry g pick r f (s ||| (1 <<< v)) (without p (g v)) (consume goals v)

theorem scanRegistry_sound (g pick : Nat → Nat) (r : Registry) (f s p : Nat) (qs : List Quota)
    (h : scanRegistry g pick r f s p qs = true) : Classified g r.entries s p qs := by
  induction f generalizing s p qs with
  | zero => simp [scanRegistry] at h
  | succ f ih =>
    cases qs with
    | nil =>
      intro C _ _ _
      exact ⟨s,r.found s h,listed_grow (by simp)⟩
    | cons q qs =>
      obtain ⟨m,k⟩ := q
      cases k with
      | zero => exact classified_drop (ih _ _ _ h)
      | succ k =>
        by_cases hz : p &&& m = 0
        · exact classified_empty hz
        · simp only [scanRegistry,beq_iff_eq,hz,if_false,Bool.and_eq_true] at h
          exact classified_split (ih _ _ _ h.1) (ih _ _ _ h.2)

def OnRange (P : Nat → Prop) (l u : Nat) := ∀ i, l≤i → i<u → P i

theorem range_join {P : Nat → Prop} {l m u} (a : OnRange P l m) (b : OnRange P m u) :
    OnRange P l u := by
  intro i il iu
  exact (Nat.lt_or_ge i m).elim (fun j => a i il j) (fun j => b i j iu)

def rangeTest (P : Nat → Bool) (l count : Nat) := (List.range count).all (fun j => P (l+j))

theorem rangeTest_sound {P : Nat → Bool} {l count : Nat} (h : rangeTest P l count = true) :
    OnRange (fun i => P i=true) l (l+count) := by
  intro i hl hu
  have j : i-l<count := by omega
  simpa [Nat.add_sub_of_le hl] using List.all_eq_true.mp h (i-l) (List.mem_range.mpr j)

theorem registry_closed {n : Nat} {r : Registry} {a b : Symbol}
    (h : OnRange (fun i => (r.has (renameMask n a b (r.entry i)))=true) 0 r.size) :
    ∀ m ∈ r.entries, renameMask n a b m ∈ r.entries := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact r.found _ (h i (Nat.zero_le _) (List.mem_range.mp hi))

end TernaryEdit35
