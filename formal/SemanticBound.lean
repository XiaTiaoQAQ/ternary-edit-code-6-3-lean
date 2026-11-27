import PrefixCounts
import RowRange

namespace TernaryEdit35

theorem smaller_graph_packing {n : Nat} {g : Nat → Nat} (ok : tableOK n g = true)
    {C : List Word} (hc : Admissible n C) :
    Packing g (C.map index) ∧ Inside (fullMask n) (C.map index) := by
  obtain ⟨hp,hin⟩ := admissible_packing hc
  refine ⟨⟨hp.nodup, ?_⟩,hin⟩
  intro i hi j hj ne
  have ilt : i < 3^n := by
    have hb := hin i hi
    simpa [fullMask] using hb
  have hh := (List.all_eq_true.mp ok) i (List.mem_range.mpr ilt)
  have heq : g i &&& conflicts n i = g i := by simpa using hh
  have hb := congrArg (fun val : Nat => val.testBit j) heq
  simpa [Nat.testBit_and, hp.compatible i hi j hj ne] using hb.symm

theorem triple_bound {n k : Nat} (hu : ∀ C, Admissible n C → C.length ≤ k) :
    ∀ C, Admissible (n+1) C → C.length ≤ 3*k := by
  intro C h
  have h₀ := head_bound hu h 0
  have h₁ := head_bound hu h 1
  have h₂ := head_bound hu h 2
  have hs := head_sum h.lengths
  omega

theorem not_seven_five {x y z m : Nat} (sum : x+y+z=m)
    (hx : x≤7) (hxy : y≤x) (hyz : z≤y)
    (first : 7≤x → 5≤y → False)
    (second : 6≤x → 6≤y → 4≤z → False)
    (third : 6≤x → 5≤y → 5≤z → False) : m ≤ 15 := by
  by_cases hm : m ≤ 15
  · exact hm
  · exfalso
    by_cases h7 : 7 ≤ x
    · exact first h7 (by omega)
    · by_cases h6 : 6 ≤ y
      · exact second (by omega) h6 (by omega)
      · exact third (by omega) (by omega) (by omega)

end TernaryEdit35
