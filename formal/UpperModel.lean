import Code35

namespace TernaryEdit35

/-- The semantic condition constraining a pair of distinct codewords. -/
def Compatible (a b : Word) : Prop := ∀ z, OneEdit a z → OneEdit b z → False

theorem Compatible.symm {a b : Word} (h : Compatible a b) : Compatible b a :=
  fun z hb ha => h z ha hb

theorem not_compatible_self (w : Word) : ¬ Compatible w w :=
  fun h => h w (.unchanged w) (.unchanged w)

structure Admissible (n : Nat) (C : List Word) : Prop where
  lengths : ∀ w ∈ C, w.length = n
  pairwise : C.Pairwise Compatible

theorem admissible35 : Admissible 6 code :=
  ⟨code_parameters.2.2, code_corrects_one_edit⟩

theorem Admissible.nodup {n : Nat} {C : List Word} (h : Admissible n C) : C.Nodup := by
  apply h.pairwise.imp
  intro a b hab heq
  subst b
  exact not_compatible_self a hab

theorem output_sound {w z : Word} : z ∈ outputs w → OneEdit w z := by
  induction w generalizing z with
  | nil =>
    intro hz
    simp only [outputs, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨a, _, rfl⟩
    · exact .unchanged _
    · exact .insert a []
  | cons a w ih =>
    intro hz
    simp only [outputs, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hz
    rcases hz with (((rfl | rfl) | ⟨b, _, rfl⟩) | ⟨b, _, rfl⟩) | ⟨v, hv, rfl⟩
    · exact .unchanged _
    · exact .delete _ _
    · exact .insert _ _
    · exact .replace _ _ _
    · exact .keep a (ih hv)

theorem output_iff {w z : Word} : z ∈ outputs w ↔ OneEdit w z :=
  ⟨output_sound, output_mem⟩

def wordList : Nat → List Word
  | 0 => [[]]
  | n+1 => (wordList n).flatMap (fun w => alphabet.map (fun a => a :: w))

@[simp] theorem mem_wordList_iff {w : Word} {n : Nat} : w ∈ wordList n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordList]
  | succ n ih =>
    cases w with
    | nil => simp [wordList]
    | cons a w => simp [wordList, ih, mem_alphabet]

theorem wordList_length (n : Nat) : (wordList n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have append_three (L : List Word) :
        (L.flatMap (fun w => alphabet.map (fun a => a :: w))).length = L.length*3 := by
      induction L with
      | nil => rfl
      | cons a t h =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, h, List.length_cons, Nat.succ_mul]
        simp [alphabet, Nat.add_comm]
    rw [wordList, append_three, ih, Nat.pow_succ]

/-- Removing a common first symbol preserves admissibility. -/
theorem prefixSlice {n : Nat} {C : List Word} (a : Symbol) (h : Admissible (n+1) C) :
    Admissible n (C.filterMap (fun w => match w with
      | [] => none
      | b :: t => if a=b then some t else none)) := by
  let slice : Word → Option Word := fun w => match w with
    | [] => none
    | b :: t => if a=b then some t else none
  have origin {w t : Word} (hg : slice w = some t) : w = a :: t := by
    cases w with
    | nil => simp [slice] at hg
    | cons b v =>
      simp only [slice] at hg
      split at hg
      next eq => cases eq; cases hg; rfl
      next => contradiction
  change Admissible n (C.filterMap slice)
  constructor
  · intro t ht
    obtain ⟨w, hw, hg⟩ := List.mem_filterMap.mp ht
    have hl := h.lengths w hw
    rw [origin hg] at hl
    simpa using hl
  · have pw := h.pairwise
    clear h
    induction pw with
    | nil => exact .nil
    | @cons w ws hw _ ih =>
      rw [List.filterMap_cons]
      split
      next => exact ih
      next t eq =>
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih⟩
        intro v hv
        obtain ⟨x, hx, hg⟩ := List.mem_filterMap.mp hv
        have pair := hw x hx
        rw [origin eq, origin hg] at pair
        exact separated_tails pair

end TernaryEdit35
