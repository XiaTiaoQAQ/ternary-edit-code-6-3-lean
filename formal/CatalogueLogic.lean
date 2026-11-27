import Classify
import PrefixCounts

namespace TernaryEdit35

def codeBits (C : List Word) := asMask (C.map index)

theorem sub_iff (m p : Nat) : m &&& p = m ↔ ∀ i, m.testBit i = true → p.testBit i = true := by
  constructor
  · intro he i hb
    have eq := congrArg (fun z : Nat => z.testBit i) he
    simpa [Nat.testBit_and,hb] using eq
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hb : m.testBit i with
    | true => simp [Nat.testBit_and,hb,h i hb]
    | false => simp [Nat.testBit_and,hb]

def renameMask (n : Nat) (a b : Symbol) (m : Nat) : Nat :=
  asMask (((List.range (3^n)).filter (fun i => m.testBit i)).map
    (fun i => index ((wordAt n i).map (swapSym a b))))

theorem rename_twice (a b : Symbol) (w : Word) :
    (w.map (swapSym a b)).map (swapSym a b) = w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [swap_inv,ih]

theorem listed_unswap {n : Nat} {C : List Word} {catalog : List Nat} (h : Admissible n C)
    (a b : Symbol) (closed : ∀ m ∈ catalog, renameMask n a b m ∈ catalog)
    (hm : Listed catalog (codeBits (renameCode a b C))) : Listed catalog (codeBits C) := by
  obtain ⟨m,hm,sub⟩ := hm
  refine ⟨_,closed m hm,(sub_iff _ _).mpr ?_⟩
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((asMask_bit _ _).mp hi)
  have old := (sub_iff _ _).mp sub v (List.mem_filter.mp hv).2
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp ((asMask_bit _ _).mp old)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  have len : (w.map (swapSym a b)).length = n := by simpa using h.lengths w hw
  have back : wordAt n v = w.map (swapSym a b) := by
    rw [← eq,←len,wordAt_index]
  apply (asMask_bit _ _).mpr
  rw [back,rename_twice]
  exact List.mem_map.mpr ⟨w,hw,rfl⟩

theorem listed_unorder {n : Nat} {C : List Word} {catalog : List Nat} (h : Admissible n C)
    (a b : Symbol) (closed : ∀ m ∈ catalog, renameMask n a b m ∈ catalog)
    (hm : Listed catalog (codeBits (orderPair a b C))) : Listed catalog (codeBits C) := by
  unfold orderPair at hm
  split at hm
  · exact hm
  · exact listed_unswap h a b closed hm

theorem listed_sorted_suffices {n k : Nat} {catalog : List Nat}
    (c01 : ∀ m ∈ catalog, renameMask n 0 1 m ∈ catalog)
    (c12 : ∀ m ∈ catalog, renameMask n 1 2 m ∈ catalog)
    (sorted : ∀ D, Admissible n D → D.length=k → headCount 1 D ≤ headCount 0 D →
        headCount 2 D ≤ headCount 1 D → Listed catalog (codeBits D))
    {C : List Word} (h : Admissible n C) (size : C.length=k) : Listed catalog (codeBits C) := by
  let A := orderPair 0 1 C
  let B := orderPair 1 2 A
  let D := orderPair 0 1 B
  have ha : Admissible n A := orderPair_adm h _ _
  have hb : Admissible n B := orderPair_adm ha _ _
  have hd : Admissible n D := orderPair_adm hb _ _
  have a01 : headCount 1 A ≤ headCount 0 A := by
    dsimp only [A,orderPair]; split <;> (try simp_all [swapSym]) <;> omega
  have b12 : headCount 2 B ≤ headCount 1 B := by
    dsimp only [B,orderPair]; split <;> (try simp_all [swapSym]) <;> omega
  have b02 : headCount 2 B ≤ headCount 0 B := by
    dsimp only [B,orderPair]; split <;> (try simp_all [swapSym]) <;> omega
  have d01 : headCount 1 D ≤ headCount 0 D := by
    dsimp only [D,orderPair]; split <;> (try simp_all [swapSym]) <;> omega
  have d12 : headCount 2 D ≤ headCount 1 D := by
    dsimp only [D,orderPair]; split <;> (try simp_all [swapSym]) <;> omega
  have hh := sorted D hd (by simpa [D,B,A] using size) d01 d12
  exact listed_unorder h 0 1 c01 (listed_unorder ha 1 2 c12 (listed_unorder hb 0 1 c01 hh))

end TernaryEdit35
