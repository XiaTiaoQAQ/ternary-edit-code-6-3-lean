import VertexBans
import GridBranches
import SemanticBound

namespace TernaryEdit35
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def anchorMiddles : List Nat := [0,17,58,78]

def initialAnchorDomains : List Domain :=
  ([1,2,3,4,5,6,7,8] : List Cell).map (fun d => ⟨d,uniformSupport 0 16384 d⟩)

theorem anchor_contradiction (impossible : GridImpossible uniformSupport initialAnchorDomains)
    {C : List Nat} (hc : Packing row6 C) (bound : ∀ i ∈ C, i<729)
    (size : ∀ c : Cell, (middleList c C).length=4)
    (pins : ∀ v ∈ anchorMiddles, v ∈ middleList 0 C) : False := by
  let ids (c : Cell) : ∃ i, i<family4.size ∧ ∀ v,(family4.entry i).testBit v=true → v∈middleList c C := by
    obtain ⟨m,hm,sub⟩ := local_fours_listed hc bound c (size c)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨i,List.mem_range.mp hi,fun v h => (asMask_bit _ _).mp ((sub_iff _ _).mp sub v h)⟩
  let pick := fun (c : Cell) => if c=0 then 16384 else Classical.choose (ids c)
  have zero : pick 0=16384 := by simp [pick]
  have hi (c : Cell) : pick c < family4.size := by
    by_cases h : c=0
    · subst c; rw [zero]; decide
    · simpa [pick,h] using (Classical.choose_spec (ids c)).1
  have present (c : Cell) (v : Nat) (on : (family4.entry (pick c)).testBit v=true) :
      v∈middleList c C := by
    by_cases h : c=0
    · subst c; rw [zero] at on
      have members : family4.entry 16384 = asMask anchorMiddles := by decide
      rw [members] at on
      exact pins v ((asMask_bit _ _).mp on)
    · exact (Classical.choose_spec (ids c)).2 v (by simpa [pick,h] using on)
  have comp : Composable uniformSupport pick := packed_composable hc bound uniformRegistry
    uniformIncidence uniform_incidence_ok (fun _ => fourMemberList) uniform_words_ok
    allVertexBans allBans_eq pick hi present
  apply impossible pick comp
  intro d hd
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hd
  have ne : (0 : Cell) ≠ c := by
    intro e; subst c; revert mem; decide
  simpa only [zero] using comp 0 c ne
end TernaryEdit35
