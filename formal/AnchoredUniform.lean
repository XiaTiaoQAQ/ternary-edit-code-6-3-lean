import AnchorSemanticBase
import AnchorJoins002
import Graph6Valid

namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def fourAnchorWords : List Word := [
  [0,0,0,0,0,0], [0,2,2,1,0,0], [0,1,1,0,2,0], [0,0,2,2,2,0]]

/-- The known four 00-endpoint words are incompatible with exactly four words in each endpoint cell. -/
theorem no_uniform_extension_of_four (C : List Word) (hc : Admissible 6 C)
    (counts : ∀ d : Cell, (middleList d (C.map index)).length=4)
    (pinned : ∀ w ∈ fourAnchorWords, w∈C) : False := by
  have table : initialAnchorDomains=anchorD0 := by rfl
  have cut : GridImpossible uniformSupport initialAnchorDomains := table ▸ anchorNo0
  obtain ⟨hp,_⟩ := smaller_graph_packing graph6_valid hc
  have bound (i : Nat) (h : i∈C.map index) : i<729 := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have k := index_lt w
    rwa [hc.lengths w hw] at k
  apply anchor_contradiction cut hp bound counts
  intro v hv
  have fixed : middleList 0 (fourAnchorWords.map index) = anchorMiddles := by decide
  rw [← fixed] at hv
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
  obtain ⟨inside,cell⟩ := List.mem_filter.mp hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inside
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w,pinned w hw,rfl⟩,cell⟩,rfl⟩

#print axioms no_uniform_extension_of_four
end TernaryEdit35
