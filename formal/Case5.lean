import Case4
import SemanticBound
import Graph5Valid
import FiveSevenFive
import FiveSixSixFour
import FiveSixFiveFive

namespace TernaryEdit35
set_option maxRecDepth 50000

theorem length_five_upper : ∀ C, Admissible 5 C → C.length ≤ 15 := by
  apply sorted_bound
  intro C hc hxy hyz
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph5_valid hc
  have c0 := count_head_index (n := 4) 0 hc.lengths
  have c1 := count_head_index (n := 4) 1 hc.lengths
  have c2 := count_head_index (n := 4) 2 hc.lengths
  rw [show headMask (4+1) 0 = 0x1249249249249249249249249249249249249249249249249249249249249 by decide] at c0
  rw [show headMask (4+1) 1 = 0x2492492492492492492492492492492492492492492492492492492492492 by decide] at c1
  rw [show headMask (4+1) 2 = 0x4924924924924924924924924924924924924924924924924924924924924 by decide] at c2
  apply not_seven_five (head_sum hc.lengths) (head_bound length_four_upper hc 0) hxy hyz
  · intro hn0 hn1
    apply noSevenFive _ hp hin
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · change 7 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 (C.map index)
      rwa [c0]
    · change 5 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 (C.map index)
      rwa [c1]
  · intro hn0 hn1 hn2
    apply noSixSixFour _ hp hin
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change 6 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 (C.map index)
      rwa [c0]
    · change 6 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 (C.map index)
      rwa [c1]
    · change 4 ≤ countIn 0x4924924924924924924924924924924924924924924924924924924924924 (C.map index)
      rwa [c2]
  · intro hn0 hn1 hn2
    apply noSixFiveFive _ hp hin
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change 6 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 (C.map index)
      rwa [c0]
    · change 5 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 (C.map index)
      rwa [c1]
    · change 5 ≤ countIn 0x4924924924924924924924924924924924924924924924924924924924924 (C.map index)
      rwa [c2]


theorem length_six_upper_45 : ∀ C, Admissible 6 C → C.length ≤ 45 :=
  triple_bound length_five_upper

#print axioms length_five_upper
#print axioms length_six_upper_45

end TernaryEdit35
