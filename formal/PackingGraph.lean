import UpperModel

namespace TernaryEdit35

def index : Word → Nat
  | [] => 0
  | a :: t => a.val + 3 * index t

def wordAt : Nat → Nat → Word
  | 0, _ => []
  | n+1, i => ⟨i % 3, Nat.mod_lt _ (by decide)⟩ :: wordAt n (i/3)

@[simp] theorem length_wordAt (n i : Nat) : (wordAt n i).length = n := by
  induction n generalizing i <;> simp [wordAt, *]

@[simp] theorem wordAt_index (w : Word) : wordAt w.length (index w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ha := a.isLt
    simp only [List.length_cons, index, wordAt, List.cons.injEq]
    constructor
    · apply Fin.ext
      change (a.val + 3 * index t) % 3 = a.val
      omega
    · have hh : (a.val + 3 * index t)/3 = index t := by omega
      simpa [hh] using ih

theorem index_lt (w : Word) : index w < 3^w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha := a.isLt
    simp only [index, List.length_cons, Nat.pow_succ]
    omega

theorem Admissible.mem_compatible {n} {C : List Word} (h : Admissible n C)
    {a b} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) : Compatible a b := by
  have pp := h.pairwise
  revert ha hb hne
  clear h
  induction pp with
  | nil => simp
  | @cons w ws head tail ih =>
    intro ha hb hne
    rcases List.mem_cons.mp ha with rfl | htailA
    · exact head _ ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hb with hwb | htailB
      · subst w
        exact (head _ htailA).symm
      · exact ih htailA htailB hne

def neighbors (n : Nat) (w : Word) : List Word :=
  ((outputs w).flatMap outputs).filter (fun v => v.length == n)

theorem neighbors_iff {n : Nat} {w v : Word} :
    v ∈ neighbors n w ↔ v.length = n ∧ ∃ z, OneEdit w z ∧ OneEdit v z := by
  simp only [neighbors, List.mem_filter, beq_iff_eq, List.mem_flatMap]
  constructor
  · rintro ⟨⟨z, hz, hv⟩, hl⟩
    exact ⟨hl, z, output_sound hz, (output_sound hv).symm⟩
  · rintro ⟨hl, z, hz, hv⟩
    exact ⟨⟨z, output_mem hz, output_mem hv.symm⟩, hl⟩

def asMask : List Nat → Nat
  | [] => 0
  | i :: rest => (1 <<< i) ||| asMask rest

@[simp] theorem asMask_bit (xs : List Nat) (i : Nat) :
    (asMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [asMask]
  | cons a t ih =>
    simp only [asMask, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def conflicts (n i : Nat) : Nat := asMask ((neighbors n (wordAt n i)).map index)

structure Packing (bad : Nat → Nat) (C : List Nat) : Prop where
  nodup : C.Nodup
  compatible : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (bad a).testBit b = false

def Inside (p : Nat) (C : List Nat) : Prop := ∀ v ∈ C, p.testBit v = true

def fullMask (n : Nat) : Nat := 2^(3^n) - 1

theorem admissible_packing {n : Nat} {C : List Word} (h : Admissible n C) :
    Packing (conflicts n) (C.map index) ∧ Inside (fullMask n) (C.map index) := by
  have back {w : Word} (hw : w ∈ C) : wordAt n (index w) = w := by
    rw [← h.lengths w hw, wordAt_index]
  have inj {u v : Word} (hu : u ∈ C) (hv : v ∈ C) (eq : index u = index v) : u=v := by
    rw [← back hu, ← back hv, eq]
  constructor
  · constructor
    · apply List.pairwise_map.mpr
      exact h.nodup.imp_of_mem (fun ha hb hab e => hab (inj ha hb e))
    · intro i hi j hj hne
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      apply Bool.eq_false_iff.mpr
      intro hit
      have mm := (asMask_bit _ _).mp hit
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp mm
      rw [back ha, neighbors_iff] at hv
      obtain ⟨hl,z,haz,hvz⟩ := hv
      have vb : v = b := by
        have rev : wordAt n (index v) = v := by rw [← hl, wordAt_index]
        rw [← rev, eq, back hb]
      subst v
      have neq : a ≠ b := fun e => hne (congrArg index e)
      exact h.mem_compatible ha hb neq z haz hvz
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
    have lt := index_lt w
    rw [h.lengths w hw] at lt
    simpa [fullMask, Nat.testBit_two_pow_sub_one] using lt


/-- A claimed conflict table only needs to mark genuine conflicts.
Each row is checked against the semantic edit relation before use. -/
def tableOK (n : Nat) (g : Nat → Nat) : Bool :=
  (List.range (3^n)).all (fun i => (g i &&& conflicts n i) == g i)

theorem table_upper {n k : Nat} {g : Nat → Nat} (ok : tableOK n g = true)
    (bound : ∀ L, Packing g L → Inside (fullMask n) L → L.length ≤ k) :
    ∀ C, Admissible n C → C.length ≤ k := by
  intro C hc
  obtain ⟨hp,hin⟩ := admissible_packing hc
  have mapped := bound (C.map index) ⟨hp.nodup, by
    intro i hi j hj ne
    have ilt : i < 3^n := by
      have := hin i hi
      simpa [fullMask] using this
    have hh := (List.all_eq_true.mp ok) i (List.mem_range.mpr ilt)
    have heq : g i &&& conflicts n i = g i := by simpa using hh
    have hb := congrArg (fun val : Nat => val.testBit j) heq
    simpa [Nat.testBit_and, hp.compatible i hi j hj ne] using hb.symm
    ⟩ hin
  simpa using mapped

end TernaryEdit35
