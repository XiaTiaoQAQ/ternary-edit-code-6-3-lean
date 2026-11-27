import FixedLeaf0
import FixedLeaf1
import FixedLeaf2
import FixedLeaf3
import FixedLeaf4
import Fixing
import SemanticBound
import Graph6Valid
namespace TernaryEdit35
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fixedJoin0 : AtMost row6 0x1b01b0030136190400000c20c36400800000000180400000000036190080c30180006d20c800a6000c30d82000180000000030d801b0c06002006c86d80030180184034d800000361b6d301b60b01b20360301b6800000180c10000 23 :=
  split_bound (v := 512) fixedLeaf0 fixedLeaf1

theorem fixedJoin1 : AtMost row6 0x1b01b0030136190400000c20c36400800000000180400000000036190080c30180006d20c800a6000c30d82000180000004030d801b0c06002006c86d80030180184034d800000361b6d301b60b01b20360301b6800000180c10000 23 :=
  split_bound (v := 338) fixedJoin0 fixedLeaf2

theorem fixedJoin2 : AtMost row6 0x1b01b0030136190400000c20c36400800000000180400002000036190080c30180006d20c800a6000c30d82000180000004030d801b0c06002006c86d80030180184034d800000361b6d301b60b01b20360301b6800000180c10000 23 :=
  split_bound (v := 541) fixedJoin1 fixedLeaf3

theorem fixedJoin3 : AtMost row6 0x1b01b0030136190400000c20c36400800000000180400002000036190180c30180006d20c800a6000c30d82000180000004030d801b0c06002006c86d80030180184034d800000361b6d301b60b01b20360301b6800000180c10000 23 :=
  split_bound (v := 500) fixedJoin2 fixedLeaf4


def twelveWords : List Word := code.filter (fun w => w.head? == some 0)

theorem twelveWords_count : twelveWords.length = 12 := by decide

theorem no_36_containing_twelve (C : List Word) (hc : Admissible 6 C)
    (contains : ∀ w ∈ twelveWords, w ∈ C) : C.length ≤ 35 := by
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph6_valid hc
  have pre : ∀ i ∈ twelveWords.map index, i ∈ C.map index := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨w,contains w hw,rfl⟩
  have upper : AtMost row6 (afterPicks row6 (twelveWords.map index) (fullMask 6)) 23 := fixedJoin3
  have bound := pinned_bound (twelveWords.map index) hp hin (by decide) pre upper
  simpa [twelveWords_count] using bound

theorem fixed_twelve_optimum :
    (∃ C, Admissible 6 C ∧ C.length = 35 ∧ ∀ w ∈ twelveWords, w ∈ C) ∧
    (∀ C, Admissible 6 C → (∀ w ∈ twelveWords, w ∈ C) → C.length ≤ 35) :=
  ⟨⟨code, admissible35, code_parameters.1, fun _ hw => (List.mem_filter.mp hw).1⟩,
   no_36_containing_twelve⟩

#print axioms fixed_twelve_optimum
end TernaryEdit35
