import PrefixCounts
namespace TernaryEdit35

/-- Each step uses one insertion, deletion or substitution, with unchanged steps allowed. -/
inductive EditPath : Nat → Word → Word → Prop where
  | zero (w) : EditPath 0 w w
  | step {k u v w} : OneEdit u v → EditPath k v w → EditPath (k+1) u w

theorem editPath_one {u v : Word} : EditPath 1 u v ↔ OneEdit u v := by
  constructor
  · intro h
    cases h with
    | step first rest => cases rest; exact first
  · intro h
    exact .step h (.zero _)

theorem editPath_two {u v : Word} :
    EditPath 2 u v ↔ ∃ z, OneEdit u z ∧ OneEdit v z := by
  constructor
  · intro h
    cases h with
    | step first rest => exact ⟨_, first, (editPath_one.mp rest).symm⟩
  · rintro ⟨z, first, last⟩
    exact .step first (editPath_one.mpr last.symm)

/-- Disjoint one-edit decoding balls exclude exactly the pairs reachable in fewer than three steps. -/
theorem compatible_iff_distance_at_least_three {u v : Word} :
    Compatible u v ↔ ∀ k, k<3 → ¬ EditPath k u v := by
  constructor
  · intro h k bound path
    have cases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases cases with rfl | rfl | rfl
    · cases path
      exact h _ (.unchanged _) (.unchanged _)
    · exact h _ (editPath_one.mp path) (.unchanged _)
    · obtain ⟨z, first, last⟩ := editPath_two.mp path
      exact h z first last
  · intro h z first last
    exact h 2 (by decide) (editPath_two.mpr ⟨z,first,last⟩)

def DistanceCode (n : Nat) (C : List Word) : Prop :=
  (∀ w∈C, w.length=n) ∧ C.Pairwise (fun u v => ∀ k, k<3 → ¬ EditPath k u v)

theorem admissible_iff_distance_code {n : Nat} {C : List Word} :
    Admissible n C ↔ DistanceCode n C := by
  constructor
  · intro h
    exact ⟨h.lengths,h.pairwise.imp (fun h => compatible_iff_distance_at_least_three.mp h)⟩
  · rintro ⟨lengths,pairs⟩
    exact ⟨lengths,pairs.imp (fun h => compatible_iff_distance_at_least_three.mpr h)⟩

theorem successor_code_bound {n k : Nat} (bound : ∀ C, Admissible n C → C.length≤k) :
    ∀ C, Admissible (n+1) C → C.length≤3*k := by
  intro C hc
  have a := head_bound bound hc 0
  have b := head_bound bound hc 1
  have c := head_bound bound hc 2
  have s := head_sum hc.lengths
  omega

#print axioms compatible_iff_distance_at_least_three
#print axioms successor_code_bound
end TernaryEdit35
