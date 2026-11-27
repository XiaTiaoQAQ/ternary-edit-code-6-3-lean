import CoverProof

namespace TernaryEdit35

def afterPicks (g : Nat → Nat) : List Nat → Nat → Nat
  | [], p => p
  | v::vs, p => afterPicks g vs (without p (g v))

theorem pinned_bound {g : Nat → Nat} {C : List Nat} (pins : List Nat) {p k : Nat}
    (hp : Packing g C) (hi : Inside p C) (nd : pins.Nodup)
    (present : ∀ v ∈ pins, v ∈ C) (bound : AtMost g (afterPicks g pins p) k) :
    C.length ≤ k + pins.length := by
  induction pins generalizing C p with
  | nil =>
    simpa using bound C hp hi
  | cons v vs ih =>
    have hv := present v (.head _)
    have pre : ∀ i ∈ vs, i ∈ C.erase v := by
      intro i hi
      have hne : i ≠ v := fun e => (List.pairwise_cons.mp nd).1 i hi e.symm
      exact (List.mem_erase_of_ne hne).mpr (present i (.tail _ hi))
    have hin : Inside (without p (g v)) (C.erase v) := by
      intro i hm
      have mem := List.mem_of_mem_erase hm
      have ne : v ≠ i := fun e => hp.nodup.not_mem_erase (e ▸ hm)
      simp [without_testBit,hi i mem,hp.compatible v hv i mem ne]
    have h := ih (hp.erase v) hin (List.pairwise_cons.mp nd).2 pre bound
    rw [List.length_erase_of_mem hv] at h
    simp only [List.length_cons]
    omega

end TernaryEdit35
