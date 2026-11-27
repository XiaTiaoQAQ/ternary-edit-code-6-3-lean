import Case5
import Graph6Valid
import PatternSearch

namespace TernaryEdit35
set_option maxHeartbeats 0

def headProfile (x y z : Nat) : List Quota :=
  [(headMask 6 0,x),(headMask 6 1,y),(headMask 6 2,z)]

def profiles36 : List (Nat × Nat × Nat) :=
  [(12,12,12), (13,12,11), (13,13,10), (14,11,11), (14,12,10), (14,13,9), (14,14,8),
   (15,11,10), (15,12,9), (15,13,8), (15,14,7), (15,15,6)]

theorem profiles36_exhaustive {x y z : Nat} (ord1 : y≤x) (ord2 : z≤y) (bound : x≤15)
    (total : x+y+z=36) : (x,y,z) ∈ profiles36 := by
  have check : ∀ a b c : Fin 16, b.val ≤ a.val → c.val ≤ b.val → a.val+b.val+c.val=36 →
      (a.val,b.val,c.val) ∈ profiles36 := by decide
  exact check ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ord1 ord2 total

theorem Admissible.take {n : Nat} {C : List Word} (h : Admissible n C) (k : Nat) :
    Admissible n (C.take k) :=
  ⟨fun w hw => h.lengths w (List.mem_of_mem_take hw),h.pairwise.sublist (List.take_sublist k C)⟩

theorem upper_of_no_exact {n k : Nat} (h : ∀ C, Admissible n C → C.length=k+1 → False) :
    ∀ C, Admissible n C → C.length ≤ k := by
  intro C hc
  apply Nat.le_of_not_gt
  intro larger
  exact h (C.take (k+1)) (hc.take _) (by simp [List.length_take,Nat.min_eq_left larger])

/-- This is a reduction, with the finite exclusions explicitly visible as hypotheses. -/
theorem six_optimal_of_profiles
    (hs : ∀ q ∈ profiles36, Excluded row6 (fullMask 6) (headProfile q.1 q.2.1 q.2.2)) :
    (∃ C, Admissible 6 C ∧ C.length=35) ∧ (∀ C, Admissible 6 C → C.length≤35) := by
  refine ⟨⟨code,admissible35,code_parameters.1⟩, ?_⟩
  apply upper_of_no_exact
  intro C hc hlen
  obtain ⟨D,hd,hsize,h01,h12⟩ := sorted_representative hc
  have sum := head_sum hd.lengths
  rw [hsize,hlen] at sum
  have bound := head_bound length_five_upper hd 0
  have mem := profiles36_exhaustive h01 h12 bound sum
  have ⟨hp,hin⟩ := smaller_graph_packing graph6_valid hd
  apply hs _ mem _ hp hin
  intro q hq
  simp only [headProfile,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp [count_head_index (n := 5) _ hd.lengths]

end TernaryEdit35
