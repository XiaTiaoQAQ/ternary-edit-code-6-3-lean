import CompleteCellFour
import FourFamilyInc
import LocalFourGraph
import GridRegistry

namespace TernaryEdit35

theorem local_fours_listed {C : List Nat} (hc : Packing row6 C)
    (bound : ∀ i ∈ C, i<729) (c : Cell) (size : (middleList c C).length=4) :
    Listed family4.entries (asMask (middleList c C)) := by
  have mc := middle_packing hc bound c
  have vertices {i : Nat} (hi : i∈middleList c C) : i<81 := (word_of_middle bound hi).2
  have inside : Inside (fullMask 4) (middleList c C) := by
    intro i hi
    change (2^81-1).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (vertices hi)
  have pack4 : Packing row4 (middleList c C) := by
    refine ⟨mc.nodup,?_⟩
    intro a ha b hb ne
    rw [←cell_row4 c a (vertices ha)]
    exact mc.compatible a ha b hb ne
  rw [← Nat.zero_or (asMask (middleList c C))]
  apply fourRegisterComplete _ pack4 inside
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  change 4 ≤ ((middleList c C).filter (fullMask 4).testBit).length
  rw [List.filter_eq_self.mpr inside,size]
  decide

def uniformRegistry (_ : Cell) := family4

def uniformIncidence (_ : Cell) (u : Nat) := if u<81 then cellOccurs u else 0

theorem uniform_incidence_ok : IncidenceOK uniformRegistry uniformIncidence := by
  intro d u i hi on
  by_cases h : u<81
  · have e := cell_occurs_iff h hi
    simpa only [uniformRegistry,uniformIncidence,if_pos h,e] using on
  · simp [uniformIncidence,h] at on

theorem uniform_words_ok : wordMembersOK uniformRegistry (fun _ => fourMemberList) :=
  fun _ _ hi _ hv => four_members hi hv

end TernaryEdit35
