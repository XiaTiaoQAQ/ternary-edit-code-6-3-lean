import Quota

namespace TernaryEdit35

def headCount (a : Symbol) (C : List Word) : Nat :=
  (C.filter (fun w => w.head? == some a)).length

def headMask (n : Nat) (a : Symbol) : Nat :=
  asMask ((List.range (3^n)).filter (fun i => i%3 == a.val))

theorem count_head_index {n : Nat} {C : List Word} (a : Symbol)
    (h : ∀ w ∈ C, w.length = n+1) :
    countIn (headMask (n+1) a) (C.map index) = headCount a C := by
  induction C with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (.head _)
    have htail := ih (fun x hx => h x (.tail _ hx))
    cases w with
    | nil => simp at hw
    | cons b t =>
      have ilt := index_lt (b::t)
      rw [hw] at ilt
      have ir : index (b::t) % 3 = b.val := by
        simp only [index]
        have := b.isLt
        omega
      have bit : (headMask (n+1) a).testBit (index (b::t)) = (b == a) := by
        apply Bool.eq_iff_iff.mpr
        simp [headMask, ilt, ir, Fin.ext_iff]
      simp only [countIn] at htail ⊢
      simp only [headCount] at htail ⊢
      simp [List.filter_cons, bit, htail]
      split <;> simp_all

def tails (a : Symbol) (C : List Word) : List Word :=
  C.filterMap (fun w => match w with
    | [] => none
    | b::t => if a=b then some t else none)

theorem tails_length (C : List Word) (a : Symbol) : (tails a C).length = headCount a C := by
  induction C with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | nil => simpa [tails,headCount] using ih
    | cons b t =>
      by_cases he : a=b
      · subst b
        simpa [tails,headCount,List.filter_cons] using ih
      · simpa [tails,headCount,List.filter_cons,he,Ne.symm he] using ih

theorem head_bound {n k : Nat} (hu : ∀ D, Admissible n D → D.length ≤ k)
    {C : List Word} (h : Admissible (n+1) C) (a : Symbol) : headCount a C ≤ k := by
  rw [← tails_length]
  exact hu _ (prefixSlice a h)

theorem head_sum {n : Nat} {C : List Word} (h : ∀ w ∈ C, w.length = n+1) :
    headCount 0 C + headCount 1 C + headCount 2 C = C.length := by
  induction C with
  | nil => rfl
  | cons w ws ih =>
    have h' := ih (fun x hx => h x (.tail _ hx))
    have hw := h w (.head _)
    cases w with
    | nil => simp at hw
    | cons b t =>
      have hp : b=0 ∨ b=1 ∨ b=2 := (by decide : ∀ s : Symbol, s=0 ∨ s=1 ∨ s=2) b
      rcases hp with he | he | he <;> subst b <;>
        simp [headCount,List.filter_cons] at h' ⊢ <;> omega

theorem OneEdit.rename (f : Symbol → Symbol) {u v : Word} (h : OneEdit u v) :
    OneEdit (u.map f) (v.map f) := by
  induction h with
  | unchanged _ => exact .unchanged _
  | insert _ _ => exact .insert _ _
  | delete _ _ => exact .delete _ _
  | replace _ _ _ => exact .replace _ _ _
  | keep _ _ ih => exact .keep _ ih

def swapSym (a b x : Symbol) : Symbol := if x=a then b else if x=b then a else x

theorem swap_inv (a b x : Symbol) : swapSym a b (swapSym a b x) = x :=
  (by decide : ∀ a b x : Symbol, swapSym a b (swapSym a b x) = x) a b x

def renameCode (a b : Symbol) (C : List Word) : List Word := C.map (List.map (swapSym a b))

theorem Admissible.swap {n : Nat} {C : List Word} (h : Admissible n C) (a b : Symbol) :
    Admissible n (renameCode a b C) := by
  let f := swapSym a b
  have back (w : Word) : (w.map f).map f = w := by
    induction w with
    | nil => rfl
    | cons s t ih => simp [f, swap_inv, ih] at *
  constructor
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    simpa using h.lengths u hu
  · apply List.pairwise_map.mpr
    apply h.pairwise.imp
    intro u v hu z hz hv
    exact hu (z.map f) (by simpa only [back] using hz.rename f)
      (by simpa only [back] using hv.rename f)

@[simp] theorem head_swap (a b c : Symbol) (C : List Word) :
    headCount c (renameCode a b C) = headCount (swapSym a b c) C := by
  induction C with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | nil => simpa [headCount,renameCode] using ih
    | cons s t =>
      have eq : (swapSym a b s == c) = (s == swapSym a b c) :=
        (by decide : ∀ a b s c, (swapSym a b s == c) = (s == swapSym a b c)) a b s c
      simp [headCount,renameCode,List.filter_cons,eq] at ih ⊢
      split <;> simp_all

@[simp] theorem length_swap (a b : Symbol) (C : List Word) : (renameCode a b C).length = C.length := by
  simp [renameCode]

/-- The three simultaneous alphabet renamings implement a three-item sorting network. -/
def orderPair (a b : Symbol) (C : List Word) : List Word :=
  if headCount b C ≤ headCount a C then C else renameCode a b C

theorem orderPair_adm {n : Nat} {C : List Word} (h : Admissible n C) (a b : Symbol) :
    Admissible n (orderPair a b C) := by
  unfold orderPair
  split
  · exact h
  · exact h.swap _ _

@[simp] theorem length_orderPair (a b : Symbol) (C : List Word) : (orderPair a b C).length = C.length := by
  unfold orderPair
  split <;> simp

theorem sorted_representative {n : Nat} {C : List Word} (h : Admissible n C) :
    ∃ D, Admissible n D ∧ D.length = C.length ∧
      headCount 1 D ≤ headCount 0 D ∧ headCount 2 D ≤ headCount 1 D := by
  let A := orderPair 0 1 C
  let B := orderPair 1 2 A
  let D := orderPair 0 1 B
  have hd : Admissible n D := orderPair_adm (orderPair_adm (orderPair_adm h 0 1) 1 2) 0 1
  have a01 : headCount 1 A ≤ headCount 0 A := by
    dsimp [A,orderPair]
    split <;> (try simp_all [swapSym]) <;> omega
  have b12 : headCount 2 B ≤ headCount 1 B := by
    dsimp [B,orderPair]
    split <;> (try simp_all [swapSym]) <;> omega
  have b02 : headCount 2 B ≤ headCount 0 B := by
    dsimp only [B,orderPair]
    split <;> (try simp_all [swapSym]) <;> omega
  have d01 : headCount 1 D ≤ headCount 0 D := by
    dsimp only [D,orderPair]
    split <;> (try simp_all [swapSym]) <;> omega
  have d12 : headCount 2 D ≤ headCount 1 D := by
    dsimp only [D,orderPair]
    split <;> (try simp_all [swapSym]) <;> omega
  exact ⟨D,hd,by simp [D,B,A],d01,d12⟩

theorem sorted_bound {n k : Nat} (hu : ∀ C, Admissible n C →
    headCount 1 C ≤ headCount 0 C → headCount 2 C ≤ headCount 1 C → C.length ≤ k) :
    ∀ C, Admissible n C → C.length ≤ k := by
  intro C hc
  obtain ⟨D,hd,size,a,b⟩ := sorted_representative hc
  simpa [size] using hu D hd a b

end TernaryEdit35
