import ClassifiedFourteen
import BoundFourteenSeeds
import PrefixRegistryBound

namespace TernaryEdit35

theorem no_36_with_fourteen (C : List Word) (a : Symbol) (hc : Admissible 6 C)
    (high : 14≤headCount a C) : C.length≤35 :=
  prefix_catalog_bound all_five_size_fourteen bound_all_fourteen C a hc high

theorem length_six_upper_39 (C : List Word) (hc : Admissible 6 C) : C.length≤39 := by
  have sum := head_sum hc.lengths
  by_cases h0 : 14≤headCount 0 C
  · have := no_36_with_fourteen C 0 hc h0; omega
  by_cases h1 : 14≤headCount 1 C
  · have := no_36_with_fourteen C 1 hc h1; omega
  by_cases h2 : 14≤headCount 2 C
  · have := no_36_with_fourteen C 2 hc h2; omega
  omega

#print axioms no_36_with_fourteen
#print axioms length_six_upper_39
end TernaryEdit35
