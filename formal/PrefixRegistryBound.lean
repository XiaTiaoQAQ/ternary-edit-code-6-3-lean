import GeneralSeeds
import SixReduction
import CatalogueLogic

namespace TernaryEdit35

theorem prefixed_tail_mem {a : Symbol} {C : List Word} {t : Word} (h : t ∈ tails a C) : a::t ∈ C := by
  obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp h
  cases w with
  | nil => simp at eq
  | cons b u =>
    change (if a=b then some u else none) = some t at eq
    split at eq
    next hab => cases hab; cases eq; exact hw
    next => contradiction

/-- A complete list of safe k-word tail sets rules out every larger leading class as well. -/
theorem prefix_catalog_bound {k : Nat} {cat : List Nat}
    (allMasks : ∀ {T : List Word}, Admissible 5 T → T.length=k → Listed cat (codeBits T))
    (allSafe : ∀ b ∈ cat, SeedBound b) (C : List Word) (a : Symbol)
    (hc : Admissible 6 C) (high : k ≤ headCount a C) : C.length ≤ 35 := by
  let D := renameCode a 0 C
  have hd : Admissible 6 D := hc.swap a 0
  have swap : swapSym a 0 0=a := (by decide : ∀ z : Symbol,swapSym z 0 0=z) a
  have hh : k≤headCount 0 D := by simpa [D,swap] using high
  let T := (tails 0 D).take k
  have ht : Admissible 5 T := (prefixSlice 0 hd).take k
  have le : k≤(tails 0 D).length := by rw [tails_length]; exact hh
  have len : T.length=k := by simp [T,List.length_take,Nat.min_eq_left le]
  obtain ⟨b,member,inside⟩ := allMasks ht len
  have safe : D.length≤35 := by
    apply allSafe b member D hd
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    have bit := (sub_iff _ _).mp inside v (List.mem_filter.mp hv).2
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp ((asMask_bit _ _).mp bit)
    apply List.mem_map.mpr
    exact ⟨0::w,prefixed_tail_mem (List.mem_of_mem_take hw),by simp [index,eq]⟩
  simpa [D] using safe

end TernaryEdit35
