import SevenRest
import Case5

namespace TernaryEdit35
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem split_count {p : Nat} (m : Nat) (C : List Nat) (h : Inside p C) :
    countIn m C + countIn (without p m) C = C.length := by
  induction C with
  | nil => rfl
  | cons v vs ih =>
    have on := h v (.head _)
    have tail := ih (fun j hj => h j (.tail _ hj))
    cases e : m.testBit v <;> simp [countIn,List.filter_cons,without_testBit,on,e] at * <;> omega

theorem five_large_class_zero {C : List Word} (hc : Admissible 5 C) (size : 12≤C.length) :
    headCount 0 C ≤ 6 := by
  have atmost := head_bound length_four_upper hc 0
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph5_valid hc
  have cnt := count_head_index (n := 4) 0 hc.lengths
  have total := split_count (headMask 5 0) _ hin
  rw [cnt,List.length_map] at total
  apply Nat.le_of_not_gt
  intro high
  apply seven_and_five_others _ hp hin
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · change 7 ≤ countIn (headMask (4+1) 0) (C.map index)
    rw [cnt]
    exact high
  · change 5 ≤ countIn (without (fullMask 5) (headMask 5 0)) _
    omega

theorem five_large_class {C : List Word} (hc : Admissible 5 C) (size : 12≤C.length) (a : Symbol) :
    headCount a C ≤ 6 := by
  have eq : swapSym a 0 0=a := (by decide : ∀ x : Symbol, swapSym x 0 0=x) a
  simpa [eq] using five_large_class_zero (hc.swap a 0) (by simpa using size)

theorem Admissible.revWords {n : Nat} {C : List Word} (h : Admissible n C) :
    Admissible n (C.map List.reverse) := by
  refine ⟨?_,List.pairwise_map.mpr ?_⟩
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    simpa using h.lengths t ht
  · apply h.pairwise.imp
    intro a b good z ha hb
    apply good z.reverse
    · simpa using ha.reverse
    · simpa using hb.reverse

/-- A leading class containing at least twelve six-letter words contains at most six ending in a given symbol. -/
theorem endpoint_cell_bound {C : List Word} (h : Admissible 6 C) (a b : Symbol)
    (high : 12≤headCount a C) : headCount b ((tails a C).map List.reverse) ≤ 6 := by
  apply five_large_class (prefixSlice a h).revWords
  rw [List.length_map]
  change 12 ≤ (tails a C).length
  rw [tails_length]
  exact high

#print axioms endpoint_cell_bound
end TernaryEdit35
