import PackingGraph

/-! A certificate checks an upper bound on a packing by branching on a vertex
and by covering possible vertices by sets that contain at most one codeword. -/
namespace TernaryEdit35

theorem Packing.erase {g : Nat → Nat} {C : List Nat} (h : Packing g C) (v : Nat) :
    Packing g (C.erase v) :=
  ⟨h.nodup.erase _, fun i hi j hj hn =>
     h.compatible i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj) hn⟩

theorem subset_inside {p q : Nat} (eq : p &&& q = p) {C : List Nat} (hp : Inside p C) :
    Inside q C := by
  intro i hi
  have hh := congrArg (fun t : Nat => t.testBit i) eq
  simpa [Nat.testBit_and, hp i hi] using hh

theorem inside_or_mask {C : List Nat} {p q : Nat} (hp : Inside p C) : Inside (p ||| q) C :=
  fun i hi => by simp [Nat.testBit_or, hp i hi]

def AtMost (g : Nat → Nat) (p k : Nat) : Prop :=
  ∀ C, Packing g C → Inside p C → C.length ≤ k

theorem empty_bound (g : Nat → Nat) : AtMost g 0 0 := by
  intro C _ hin
  cases C with
  | nil => decide
  | cons a l => have hh := hin a (List.Mem.head _); simp at hh

def without (p banned : Nat) : Nat := p ^^^ (p &&& banned)

theorem without_testBit (p banned i : Nat) : (without p banned).testBit i =
    (p.testBit i && !banned.testBit i) := by
  simp only [without, Nat.testBit_xor, Nat.testBit_and]
  cases p.testBit i <;> cases banned.testBit i <;> decide

theorem split_bound {g : Nat → Nat} {p k v : Nat}
    (skip : AtMost g (without p (1 <<< v)) (k+1))
    (take : AtMost g (without p (g v)) k) :
    AtMost g p (k+1) := by
  intro C pack inside
  by_cases hv : v ∈ C
  · have ht := take (C.erase v) (pack.erase _) (by
      intro i hi
      have mem := List.mem_of_mem_erase hi
      have ne : v ≠ i := fun e => pack.nodup.not_mem_erase (e ▸ hi)
      simp [without_testBit, inside _ mem, pack.compatible v hv i mem ne])
    rw [List.length_erase_of_mem hv] at ht
    omega
  · apply skip C pack
    intro i hi
    have ne : v ≠ i := fun e => hv (e ▸ hi)
    simp [without_testBit, Nat.one_shiftLeft, Nat.testBit_two_pow, ne, inside i hi]

/-- All members of a bucket that are chosen by a packing coincide. -/
def Bucket (g : Nat → Nat) (b : Nat) : Prop :=
  ∀ i j, b.testBit i = true → b.testBit j = true → i ≠ j → (g i).testBit j = true

theorem bucket_bound {g : Nat → Nat} {b : Nat} (valid : Bucket g b) : AtMost g b 1 := by
  intro C pack inside
  cases C with
  | nil => decide
  | cons a C =>
    cases C with
    | nil => simp
    | cons x C =>
      have ha : a ∈ a :: x :: C := .head _
      have hx : x ∈ a :: x :: C := .tail _ (.head _)
      have hn : a ≠ x := fun eq => (List.pairwise_cons.mp pack.nodup).1 x (.head _) eq
      have e := valid a x (inside a ha) (inside x hx) hn
      rw [pack.compatible a ha x hx hn] at e
      contradiction

theorem union_bound {g : Nat → Nat} {a b k m : Nat}
    (ha : AtMost g a k) (hb : AtMost g b m) : AtMost g (a ||| b) (k+m) := by
  intro C hc hi
  let f := fun x => a.testBit x
  have filter_pack (q : Nat → Bool) : Packing g (C.filter q) :=
    ⟨hc.nodup.sublist (List.filter_sublist _), fun x hx y hy hn =>
      hc.compatible x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hn⟩
  have h₁ := ha (C.filter f) (filter_pack _) (fun _ hx => (List.mem_filter.mp hx).2)
  have h₂ := hb (C.filter (fun x => !f x)) (filter_pack _) (by
    intro x hx
    have ⟨hm,hn⟩ := List.mem_filter.mp hx
    have he := hi x hm
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    exact he.resolve_left (by simpa [f] using hn))
  have hlen := (List.filter_append_perm f C).length_eq
  simp only [List.length_append] at hlen
  omega

def joined : List Nat → Nat
  | [] => 0
  | v :: t => v ||| joined t

theorem joined_bound {g : Nat → Nat} (b : List Nat) (h : ∀ v ∈ b, Bucket g v) :
    AtMost g (joined b) b.length := by
  induction b with
  | nil => exact empty_bound g
  | cons v t ih =>
    have hv := bucket_bound (h v (.head _))
    have ht := ih (fun x hx => h x (.tail _ hx))
    simpa [joined, Nat.add_comm] using union_bound hv ht

def bucketCheck (g : Nat → Nat) (n b : Nat) : Bool :=
  decide (b < 2^n) && (List.range n).all (fun i =>
    !b.testBit i || (b &&& ((1 <<< i) ||| g i)) == b)

theorem bucketCheck_sound {g : Nat → Nat} {n b : Nat} (h : bucketCheck g n b = true) : Bucket g b := by
  simp only [bucketCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro i j hi hj hne
  have ilt : i < n := by
    apply Nat.lt_of_not_ge
    intro hge
    have p : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) hge
    have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.1 p)
    simp [hi] at hf
  have row := h.2 i (List.mem_range.mpr ilt)
  simp only [hi, Bool.not_true, Bool.false_or, beq_iff_eq] at row
  have hj' := congrArg (fun x : Nat => x.testBit j) row
  simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    hne, hj] using hj'

inductive BoundTree where
  | empty
  | cover (classes : List Nat)
  | split (v : Nat) (skip take : BoundTree)
deriving Repr

def BoundTree.check (g : Nat → Nat) (width : Nat) : BoundTree → Nat → Nat → Bool
  | .empty, p, _ => p == 0
  | .cover bins, p, k =>
    decide (bins.length ≤ k) && (p &&& joined bins == p) && bins.all (bucketCheck g width)
  | .split v skip take, p, k+1 =>
    skip.check g width (without p (1 <<< v)) (k+1) &&
    take.check g width (without p (g v)) k
  | .split _ _ _, _, 0 => false

theorem BoundTree.sound (t : BoundTree) (g : Nat → Nat) (width : Nat) {p k : Nat}
    (h : t.check g width p k = true) : AtMost g p k := by
  induction t generalizing p k with
  | empty =>
    simp [BoundTree.check] at h
    subst p
    intro C hc hi
    have le := empty_bound g C hc hi
    omega
  | cover bins =>
    simp only [BoundTree.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
    intro C hc hi
    obtain ⟨⟨hle, hcov⟩, hval⟩ := h
    have hb := joined_bound bins (fun v hv => bucketCheck_sound (hval v hv))
    exact Nat.le_trans (hb C hc (subset_inside hcov hi)) hle
  | split v s t iskip itake =>
    cases k with
    | zero => simp [BoundTree.check] at h
    | succ k =>
      simp only [BoundTree.check, Bool.and_eq_true] at h
      exact split_bound (iskip h.1) (itake h.2)

end TernaryEdit35
