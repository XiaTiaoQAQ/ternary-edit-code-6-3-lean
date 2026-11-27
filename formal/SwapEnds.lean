import PrefixCounts

namespace TernaryEdit35

theorem tails_cons_word (a b : Symbol) (w : Word) (C : List Word) :
    tails a ((b::w)::C) = (if a=b then w::tails a C else tails a C) := by
  by_cases h : a=b <;> simp [tails,List.filterMap_cons,h]

theorem renamed_tails (a b c : Symbol) (C : List Word) :
    tails c (renameCode a b C) = renameCode a b (tails (swapSym a b c) C) := by
  induction C with
  | nil => rfl
  | cons w C ih =>
    cases w with
    | nil => exact ih
    | cons s w =>
      have eq : c=swapSym a b s ↔ swapSym a b c=s := by
        constructor <;> intro h
        · rw [h,swap_inv]
        · rw [←h,swap_inv]
      change tails c ((swapSym a b s::w.map (swapSym a b))::renameCode a b C) = renameCode a b (tails (swapSym a b c) ((s::w)::C))
      rw [tails_cons_word,tails_cons_word]
      by_cases h : c=swapSym a b s
      · have j := eq.mp h
        simp only [if_pos h,if_pos j]
        exact congrArg (List.cons (w.map (swapSym a b))) ih
      · have j := fun e => h (eq.mpr e)
        simp only [if_neg h,if_neg j]
        exact ih

theorem reverse_renamed (a b : Symbol) (C : List Word) :
    (renameCode a b C).map List.reverse = renameCode a b (C.map List.reverse) := by
  induction C with
  | nil => rfl
  | cons w C ih =>
    change (w.map (swapSym a b)).reverse :: (renameCode a b C).map List.reverse = w.reverse.map (swapSym a b) :: renameCode a b (C.map List.reverse)
    rw [List.map_reverse,ih]

theorem rename_ends (a b c d : Symbol) (C : List Word) :
    headCount d ((tails c (renameCode a b C)).map List.reverse) =
      headCount (swapSym a b d) ((tails (swapSym a b c) C).map List.reverse) := by
  rw [renamed_tails,reverse_renamed,head_swap]

end TernaryEdit35
