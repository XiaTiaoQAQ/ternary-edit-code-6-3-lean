import SwapEnds
import DoubleSix01
import DoubleSix02
import DoubleSix12
import PrefixRegistryBound
import PackSixPair0000
import PackSixPair0001
namespace TernaryEdit35
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
def lastMask5 (b : Symbol) := asMask ((List.range 243).filter (fun i => i/81 == b.val))

theorem five_last_bits (b : Symbol) {w : Word} (len : w.length=5) :
    (lastMask5 b).testBit (index w) = (w.reverse.head? == some b) := by
  have h := index_lt w
  rw [len] at h
  have ck := (by decide : ∀ b : Symbol, ∀ j : Fin 243,
      (lastMask5 b).testBit j.val = ((wordAt 5 j.val).reverse.head? == some b)) b ⟨index w,h⟩
  have eq : wordAt 5 (index w)=w := by rw [←len,wordAt_index]
  simpa only [eq] using ck

theorem count_last_index {T : List Word} (b : Symbol) (hs : ∀ w ∈ T,w.length=5) :
    countIn (lastMask5 b) (T.map index) = headCount b (T.map List.reverse) := by
  induction T with
  | nil => rfl
  | cons a t ih =>
    have eq := five_last_bits b (hs a (.head _))
    have tail := ih (fun w hw => hs w (.tail _ hw))
    cases h : (a.reverse.head? == some b) <;>
      simp only [countIn,headCount,List.map_cons,List.filter_cons,eq,h,Bool.false_eq_true,if_false,if_true,List.length_cons] at tail ⊢ <;> omega

theorem at_end_sixes {T : List Word} (h : Admissible 5 T) (a b : Symbol) (diff : a≠b)
    (ha : 6≤headCount a (T.map List.reverse)) (hb : 6≤headCount b (T.map List.reverse)) :
    Listed sixTwice (codeBits T) := by
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph5_valid h
  rw [←count_last_index a h.lengths] at ha
  rw [←count_last_index b h.lengths] at hb
  have cases : (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=1 ∧ b=0) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=2 ∧ b=1) := (by decide : ∀ a b : Symbol,a≠b → (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=1 ∧ b=0) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=2 ∧ b=1)) a b diff
  change Listed sixTwice (asMask (T.map index))
  rw [←Nat.zero_or (asMask (T.map index))]
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply classifiedEnd01 _ hp hin
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ha
    · exact hb
  · apply classifiedEnd02 _ hp hin
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ha
    · exact hb
  · apply classifiedEnd01 _ hp hin
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact hb
    · exact ha
  · apply classifiedEnd12 _ hp hin
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ha
    · exact hb
  · apply classifiedEnd02 _ hp hin
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact hb
    · exact ha
  · apply classifiedEnd12 _ hp hin
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact hb
    · exact ha

theorem sixPair_safe : ∀ m ∈ sixTwice, SeedBound m := by
  intro m hm
  simp only [sixTwice,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact certifiedSixPair_0
  · exact certifiedSixPair_1
  · exact certifiedSixPair_2
  · exact certifiedSixPair_3
  · exact certifiedSixPair_4
  · exact certifiedSixPair_5

theorem two_six_endings_zero {C : List Word} (hc : Admissible 6 C) (a b : Symbol) (diff : a≠b)
    (ha : 6≤headCount a ((tails 0 C).map List.reverse))
    (hb : 6≤headCount b ((tails 0 C).map List.reverse)) : C.length≤35 := by
  obtain ⟨m,hm,sub⟩ := at_end_sixes (prefixSlice 0 hc) a b diff ha hb
  apply sixPair_safe m hm C hc
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have on := (sub_iff _ _).mp sub j (List.mem_filter.mp hj).2
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp ((asMask_bit _ _).mp on)
  exact List.mem_map.mpr ⟨0::w,prefixed_tail_mem hw,by simp [index,eq]⟩

theorem two_six_endings {C : List Word} (hc : Admissible 6 C) (first a b : Symbol) (diff : a≠b)
    (ha : 6≤headCount a ((tails first C).map List.reverse))
    (hb : 6≤headCount b ((tails first C).map List.reverse)) : C.length≤35 := by
  have f0 : swapSym first 0 0=first := (by decide : ∀ z : Symbol,swapSym z 0 0=z) first
  have e : swapSym first 0 a ≠ swapSym first 0 b := by
    intro he
    have z := congrArg (swapSym first 0) he
    exact diff (by simpa [swap_inv] using z)
  have aa : 6≤headCount (swapSym first 0 a) ((tails 0 (renameCode first 0 C)).map List.reverse) := by
    rw [rename_ends,swap_inv,f0]; exact ha
  have bb : 6≤headCount (swapSym first 0 b) ((tails 0 (renameCode first 0 C)).map List.reverse) := by
    rw [rename_ends,swap_inv,f0]; exact hb
  simpa using two_six_endings_zero (hc.swap first 0) _ _ e aa bb

#print axioms two_six_endings
end TernaryEdit35
