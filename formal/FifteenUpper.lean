import AllExtremalSeeds
import ExtremeFive

namespace TernaryEdit35

theorem tails_origin {a : Symbol} {C : List Word} {t : Word} (h : t ∈ tails a C) : a::t ∈ C := by
  obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp h
  cases w with
  | nil => simp at eq
  | cons b u =>
    change (if a=b then some u else none) = some t at eq
    split at eq
    next he => cases he; cases eq; exact hw
    next => contradiction

theorem fifteen_zero_upper {C : List Word} (hc : Admissible 6 C) (high : 15 ≤ headCount 0 C) :
    C.length ≤ 35 := by
  let T := tails 0 C
  have ht : Admissible 5 T := prefixSlice 0 hc
  have size : T.length=15 := by
    have max := length_five_upper T ht
    have lh : T.length=headCount 0 C := tails_length _ _
    omega
  obtain ⟨b,member,inside⟩ := all_length_five_extrema ht size
  apply allSeedBounds b member C hc
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  have bit := (sub_iff _ _).mp inside v (List.mem_filter.mp hv).2
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp ((asMask_bit _ _).mp bit)
  apply List.mem_map.mpr
  exact ⟨0::w,tails_origin hw,by simp [index,eq]⟩

theorem no_36_with_fifteen (C : List Word) (a : Symbol) (hc : Admissible 6 C)
    (high : 15 ≤ headCount a C) : C.length ≤ 35 := by
  have eq : swapSym a 0 0 = a := (by decide : ∀ x : Symbol, swapSym x 0 0 = x) a
  have moved : 15 ≤ headCount 0 (renameCode a 0 C) := by simpa [eq] using high
  simpa using fifteen_zero_upper (hc.swap a 0) moved

/-- If no first-symbol class reaches 15, the three counts sum to at most 42. -/
theorem length_six_upper_42 (C : List Word) (hc : Admissible 6 C) : C.length ≤ 42 := by
  have hs := head_sum hc.lengths
  by_cases h0 : 15 ≤ headCount 0 C
  · have := no_36_with_fifteen C 0 hc h0; omega
  by_cases h1 : 15 ≤ headCount 1 C
  · have := no_36_with_fifteen C 1 hc h1; omega
  by_cases h2 : 15 ≤ headCount 2 C
  · have := no_36_with_fifteen C 2 hc h2; omega
  omega

#print axioms no_36_with_fifteen
#print axioms length_six_upper_42
end TernaryEdit35
