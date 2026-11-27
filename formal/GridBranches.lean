import TraceGrid

namespace TernaryEdit35

def GridImpossible (r : Support) (ds : List Domain) := ∀ x, Composable r x → Live ds x → False

def remaining (ds : List Domain) (c : Cell) := ds.filter (fun q => q.cell != c)

def advanced (r : Support) (ds : List Domain) (c : Cell) (v : Nat) := (remaining ds c).map (prune r c v)

/-- Each enumerated choice has either a checked empty neighbouring domain or its own subproof. -/
theorem grid_branch {r : Support} {ds : List Domain} {c : Cell} {p pos keep : Nat}
    (atPos : ds[pos]?=some ⟨c,p⟩) (vs : List Nat) (represented : asMask vs=keep)
    (pick : Nat → Nat) (bits : Nat)
    (covers : allBits pick (fun v => keep.testBit v || hasEmpty (advanced r ds c v)) bits p=true)
    (children : ∀ v∈vs, GridImpossible r (advanced r ds c v)) : GridImpossible r ds := by
  intro x consistent live
  have mem := List.getElem?_mem atPos
  have on : p.testBit (x c)=true := live ⟨c,p⟩ mem
  have claim := allBits_sound _ _ _ _ covers on
  have res : Live (advanced r ds c (x c)) x :=
    prune_live consistent (fun q hq => live q (List.mem_filter.mp hq).1) c
  rw [no_empty_live res,Bool.or_false,←represented] at claim
  exact children _ ((asMask_bit _ _).mp claim) x consistent res

end TernaryEdit35
