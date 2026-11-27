import Fixing
import SemanticBound
import Graph6Valid

namespace TernaryEdit35

/-- Six-digit indices whose first letter is zero and whose five-digit suffix
belongs to the supplied mask. -/
def pinsFor (b : Nat) : List Nat :=
  ((List.range 243).filter b.testBit).map (fun i => 3*i)

def SeedBound (b : Nat) : Prop :=
  ∀ C, Admissible 6 C → (∀ i ∈ pinsFor b, i ∈ C.map index) → C.length ≤ 35

theorem seed_checked (b : Nat) (distinct : (pinsFor b).Nodup) (size : (pinsFor b).length = 15)
    (upper : AtMost row6 (afterPicks row6 (pinsFor b) (fullMask 6)) 20) : SeedBound b := by
  intro C hc hfix
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph6_valid hc
  have hh := pinned_bound (pinsFor b) hp hin distinct hfix upper
  simpa [size] using hh

end TernaryEdit35
