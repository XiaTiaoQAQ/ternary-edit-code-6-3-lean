import FastBankSem
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fromMatrix (p : Array Nat) (c : Cell) := p[c.val]?.getD 0
def matrixBound (p : Array Nat) := ∀ C : List Nat, Packing row6 C → (∀ i∈C,i<729) →
  (∀ c,(middleList c C).length=fromMatrix p c) → False
theorem matrixBySearch (p : Array Nat) (small : ∀ c,fromMatrix p c<8) (root : Cell)
    (tested : OnRange (fun i => gridAt (fromMatrix p) root i=true) 0 (tier (fromMatrix p root)).size) :
    matrixBound p := by
  intro C hc bound counts
  exact verified_grid_profile _ small root tested hc bound counts

end TernaryEdit35.Fast
