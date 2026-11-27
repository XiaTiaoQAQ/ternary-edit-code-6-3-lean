import Max744
import Max663
import Max654
import Max555
import Closed01
import Closed12
import Case5
namespace TernaryEdit35
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem all_length_five_extrema {C : List Word} (hc : Admissible 5 C) (size : C.length=15) :
    Listed extremalMasks (codeBits C) := by
  apply listed_sorted_suffices closed01 closed12 _ hc size
  intro D hd hsize h01 h12
  have sum := head_sum hd.lengths
  rw [hsize] at sum
  have b0 := head_bound length_four_upper hd 0
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph5_valid hd
  have c0 := count_head_index (n := 4) 0 hd.lengths
  rw [show headMask (4+1) 0 = 0x1249249249249249249249249249249249249249249249249249249249249 by decide] at c0
  have c1 := count_head_index (n := 4) 1 hd.lengths
  rw [show headMask (4+1) 1 = 0x2492492492492492492492492492492492492492492492492492492492492 by decide] at c1
  have c2 := count_head_index (n := 4) 2 hd.lengths
  rw [show headMask (4+1) 2 = 0x4924924924924924924924924924924924924924924924924924924924924 by decide] at c2
  have h75 : ¬(7 ≤ headCount 0 D ∧ 5 ≤ headCount 1 D) := by
    rintro ⟨h0,h1⟩
    apply noSevenFive _ hp hin
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · change 7 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 _
      rwa [c0]
    · change 5 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 _
      rwa [c1]
  have cases : (headCount 0 D = 7 ∧ headCount 1 D = 4 ∧ headCount 2 D = 4) ∨
        (headCount 0 D = 6 ∧ headCount 1 D = 6 ∧ headCount 2 D = 3) ∨
        (headCount 0 D = 6 ∧ headCount 1 D = 5 ∧ headCount 2 D = 4) ∨
        (headCount 0 D = 5 ∧ headCount 1 D = 5 ∧ headCount 2 D = 5) := by omega
  rcases cases with a | a | a | a
  · have hf := classified744 _ hp hin (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · change 7 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 _
        rw [c0]
        omega
      · change 4 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 _
        rw [c1]
        omega
      · change 4 ≤ countIn 0x4924924924924924924924924924924924924924924924924924924924924 _
        rw [c2]
        omega)
    simpa [codeBits] using hf
  · have hf := classified663 _ hp hin (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · change 6 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 _
        rw [c0]
        omega
      · change 6 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 _
        rw [c1]
        omega
      · change 3 ≤ countIn 0x4924924924924924924924924924924924924924924924924924924924924 _
        rw [c2]
        omega)
    simpa [codeBits] using hf
  · have hf := classified654 _ hp hin (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · change 6 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 _
        rw [c0]
        omega
      · change 5 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 _
        rw [c1]
        omega
      · change 4 ≤ countIn 0x4924924924924924924924924924924924924924924924924924924924924 _
        rw [c2]
        omega)
    simpa [codeBits] using hf
  · have hf := classified555 _ hp hin (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · change 5 ≤ countIn 0x1249249249249249249249249249249249249249249249249249249249249 _
        rw [c0]
        omega
      · change 5 ≤ countIn 0x2492492492492492492492492492492492492492492492492492492492492 _
        rw [c1]
        omega
      · change 5 ≤ countIn 0x4924924924924924924924924924924924924924924924924924924924924 _
        rw [c2]
        omega)
    simpa [codeBits] using hf

#print axioms all_length_five_extrema
end TernaryEdit35
