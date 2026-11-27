import Std

/-! A kernel-checked witness for 35 ternary words of length six and
unit-cost edit distance at least three. Run with Lean 4.14.0. -/

namespace TernaryEdit35

abbrev Symbol := Fin 3
abbrev Word := List Symbol

def alphabet : List Symbol := [0, 1, 2]

theorem mem_alphabet (a : Symbol) : a ∈ alphabet :=
  (by decide : ∀ b : Symbol, b ∈ alphabet) a

/-- A word received after zero or one unit-cost edits. -/
inductive OneEdit : Word → Word → Prop where
  | unchanged (w) : OneEdit w w
  | insert (a : Symbol) (w) : OneEdit w (a :: w)
  | delete (a : Symbol) (w) : OneEdit (a :: w) w
  | replace (a b : Symbol) (w) : OneEdit (a :: w) (b :: w)
  | keep (a : Symbol) {u v} : OneEdit u v → OneEdit (a :: u) (a :: v)

/-- Enumerate all possible received words, including the input itself. -/
def outputs : Word → List Word
  | [] => [] :: alphabet.map (fun b => [b])
  | a :: w =>
      [a :: w, w] ++ alphabet.map (fun b => b :: a :: w) ++
      alphabet.map (fun b => b :: w) ++ (outputs w).map (fun v => a :: v)

theorem output_mem {u v : Word} (h : OneEdit u v) : v ∈ outputs u := by
  induction h with
  | unchanged w => cases w <;> simp [outputs]
  | insert a w =>
    cases w with
    | nil => simp [outputs, mem_alphabet]
    | cons b w => simp [outputs, mem_alphabet]
  | delete a w => simp [outputs]
  | replace a b w => simp [outputs, mem_alphabet]
  | keep a h ih => simp [outputs, ih]

/-- Starting at 1 keeps leading zeroes and word lengths in the encoding. -/
def label (w : Word) : Nat := w.foldl (fun acc a => 3 * acc + a.val) 1

/-- Each received word sets its bit in a finite incidence mask. -/
def mask : List Word → Nat
  | [] => 0
  | w :: ws => (1 <<< label w) ||| mask ws

theorem member_bit {w : Word} {ws : List Word} (h : w ∈ ws) :
    (mask ws).testBit (label w) = true := by
  induction ws with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp [mask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · simp [mask, Nat.testBit_or, ih ht]

def separated (u v : Word) : Prop := mask (outputs u) &&& mask (outputs v) = 0

instance (u v : Word) : Decidable (separated u v) := inferInstanceAs (Decidable (_ = _))

theorem no_common_output {u v : Word} (h : separated u v) :
    ∀ z, OneEdit u z → OneEdit v z → False := by
  intro z hu hv
  have hl := member_bit (output_mem hu)
  have hr := member_bit (output_mem hv)
  have hb := congrArg (fun bits : Nat => bits.testBit (label z)) h
  simp [Nat.testBit_and, Nat.zero_testBit, hl, hr] at hb

/-- Reversing one edit costs at most one edit. -/
theorem OneEdit.symm {u v : Word} (h : OneEdit u v) : OneEdit v u := by
  induction h with
  | unchanged w => exact .unchanged w
  | insert a w => exact .delete a w
  | delete a w => exact .insert a w
  | replace a b w => exact .replace b a w
  | keep a _ ih => exact .keep a ih

/-- An edit can be performed after a common prefix. -/
theorem OneEdit.prepend (p : Word) {u v : Word} (h : OneEdit u v) :
    OneEdit (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .keep a ih

/-- An edit can be performed before a common suffix. -/
theorem OneEdit.append_tail {u v : Word} (h : OneEdit u v) (t : Word) :
    OneEdit (u ++ t) (v ++ t) := by
  induction h with
  | unchanged w => exact .unchanged _
  | insert a w => exact .insert _ _
  | delete a w => exact .delete _ _
  | replace a b w => exact .replace _ _ _
  | keep a _ ih => exact .keep a ih

theorem OneEdit.reverse {u v : Word} (h : OneEdit u v) : OneEdit u.reverse v.reverse := by
  induction h with
  | unchanged w => exact .unchanged _
  | insert a w => simpa using OneEdit.prepend w.reverse (.insert a ([] : Word))
  | delete a w => simpa using OneEdit.prepend w.reverse (.delete a ([] : Word))
  | replace a b w => simpa using OneEdit.prepend w.reverse (.replace a b ([] : Word))
  | keep a _ ih => simpa using ih.append_tail [a]

/-- Members of a single first-symbol class must have mutually separated tails. -/
theorem separated_tails {a : Symbol} {u v : Word}
    (h : ∀ z, OneEdit (a :: u) z → OneEdit (a :: v) z → False) :
    ∀ z, OneEdit u z → OneEdit v z → False :=
  fun z hu hv => h (a :: z) (.keep a hu) (.keep a hv)

/-- Reversal exchanges first and last symbols and preserves single-error correction. -/
theorem reverse_separation {u v : Word}
    (h : ∀ z, OneEdit u z → OneEdit v z → False) :
    ∀ z, OneEdit u.reverse z → OneEdit v.reverse z → False := by
  intro z hu hv
  exact h z.reverse (by simpa using hu.reverse) (by simpa using hv.reverse)

def code : List Word := [
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 2],
  [0, 0, 2, 2, 2, 0],
  [0, 1, 0, 2, 2, 1],
  [0, 1, 1, 0, 2, 0],
  [0, 1, 1, 1, 0, 1],
  [0, 1, 2, 1, 1, 2],
  [0, 2, 0, 0, 2, 2],
  [0, 2, 1, 2, 0, 2],
  [0, 2, 2, 0, 1, 1],
  [0, 2, 2, 1, 0, 0],
  [1, 0, 0, 2, 0, 2],
  [1, 0, 1, 1, 2, 1],
  [1, 0, 2, 0, 1, 0],
  [1, 1, 0, 0, 1, 2],
  [1, 1, 1, 1, 1, 0],
  [1, 1, 1, 2, 2, 2],
  [1, 1, 2, 0, 2, 1],
  [1, 1, 2, 2, 0, 0],
  [1, 2, 0, 2, 2, 0],
  [1, 2, 1, 0, 0, 0],
  [1, 2, 1, 2, 1, 1],
  [1, 2, 2, 1, 2, 2],
  [2, 0, 0, 0, 2, 1],
  [2, 0, 1, 2, 0, 0],
  [2, 0, 2, 1, 0, 1],
  [2, 0, 2, 2, 1, 2],
  [2, 1, 0, 1, 0, 2],
  [2, 1, 1, 0, 1, 1],
  [2, 1, 2, 1, 2, 0],
  [2, 2, 0, 0, 1, 0],
  [2, 2, 1, 1, 1, 2],
  [2, 2, 2, 0, 0, 2],
  [2, 2, 2, 2, 2, 1]]

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem code_parameters : code.length = 35 ∧ code.Nodup ∧ ∀ w ∈ code, w.length = 6 := by
  decide

theorem code_pair_check : code.Pairwise separated := by
  decide

theorem code_corrects_one_edit :
    code.Pairwise (fun u v => ∀ z, OneEdit u z → OneEdit v z → False) :=
  code_pair_check.imp (fun h => no_common_output h)

/-- Since OneEdit includes unchanged, this excludes every path of length at most two. -/
theorem code_requires_three_edits :
    code.Pairwise (fun u v => ∀ z, OneEdit u z → OneEdit z v → False) :=
  code_corrects_one_edit.imp (fun h z hu hv => h z hu hv.symm)

theorem exists_code35 : ∃ C : List Word, C.length = 35 ∧ C.Nodup ∧
    (∀ w ∈ C, w.length = 6) ∧
    C.Pairwise (fun u v => ∀ z, OneEdit u z → OneEdit z v → False) :=
  ⟨code, code_parameters.1, code_parameters.2.1, code_parameters.2.2, code_requires_three_edits⟩

/-- Two members attain the lower distance bound by three substitutions. -/
theorem three_edits_attained :
    ∃ u ∈ code, ∃ v ∈ code, u ≠ v ∧ ∃ s t, OneEdit u s ∧ OneEdit s t ∧ OneEdit t v := by
  refine ⟨[0,0,0,0,0,0], by decide, [0,0,0,1,1,1], by decide, by decide,
          [0,0,0,1,0,0], [0,0,0,1,1,0], ?_, ?_, ?_⟩
  · exact .keep 0 (.keep 0 (.keep 0 (.replace 0 1 [0,0])))
  · exact .keep 0 (.keep 0 (.keep 0 (.keep 1 (.replace 0 1 [0]))))
  · exact .keep 0 (.keep 0 (.keep 0 (.keep 1 (.keep 1 (.replace 0 1 [])))))

#print axioms code_parameters
#print axioms code_pair_check
#print axioms exists_code35
#print axioms three_edits_attained
#print axioms separated_tails
#print axioms reverse_separation

end TernaryEdit35
