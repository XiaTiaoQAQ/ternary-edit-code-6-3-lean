import FastTwinSem
import GridBatchSpec
import PrefixCounts
namespace TernaryEdit35.Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def witnessMatrix : Array Nat := #[4,4,4,5,3,4,3,4,4]
def witnessSeed := asMask ((tails 0 code).map index)

theorem witness_cell_counts : ∀ c : Cell,
    (middleList c (code.map index)).length=fromMatrix witnessMatrix c := by decide

theorem witness_has_grid_anchor :
    (tierRegistry 4).entry 16384=asMask (middleList 0 (code.map index)) := by native_decide

/-- Both upper-bound search procedures must retain the known 35-word solution. -/
theorem both_accept_witness :
    gridMatrixAt witnessMatrix 0 16384=false ∧ directCheck witnessSeed 12 10=false := by
  native_decide

#print axioms both_accept_witness
end TernaryEdit35.Fast
