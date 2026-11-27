import BalancedGlobal
import HighGlobal
import HighNativeComplete
import CatalogThirteenExact
import AllMatrixBounds
import SixReduction
import DistanceSize
namespace TernaryEdit35
set_option maxHeartbeats 0

/-- Unrestricted exact optimum on six ternary symbols with insertion, deletion and substitution. -/
theorem six_ternary_edit_optimum :
    (∃ C : List Word, Admissible 6 C ∧ C.length=35) ∧
    ∀ C : List Word, Admissible 6 C → C.length≤35 := by
  refine ⟨⟨code,admissible35,code_parameters.1⟩,?_⟩
  apply upper_of_no_exact
  intro C hc hlen
  have rows := Fast.all_heads_twelve Fast.exact_thirteen_cover Fast.high13_all_checked hc hlen
  have cols := Fast.all_heads_twelve Fast.exact_thirteen_cover Fast.high13_all_checked
    hc.revWords (by simpa only [List.length_map] using hlen)
  exact Fast.no_balanced_of_representatives Fast.no_representative hc rows cols

#print axioms six_ternary_edit_optimum

theorem six_edit_distance_optimum :
    (∃ C, DistanceCode 6 C ∧ C.length=35) ∧
    ∀ C, DistanceCode 6 C → C.length≤35 := by
  obtain ⟨⟨C,hc,hlen⟩,upper⟩ := six_ternary_edit_optimum
  exact ⟨⟨C,admissible_iff_distance_code.mp hc,hlen⟩,
    fun D hd => upper D (admissible_iff_distance_code.mpr hd)⟩

theorem seven_edit_upper : ∀ C, Admissible 7 C → C.length≤105 :=
  successor_code_bound six_ternary_edit_optimum.2

theorem eight_edit_upper : ∀ C, Admissible 8 C → C.length≤315 :=
  successor_code_bound seven_edit_upper

#print axioms six_edit_distance_optimum
#print axioms seven_edit_upper
#print axioms eight_edit_upper
end TernaryEdit35
