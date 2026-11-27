import CatalogShape
namespace TernaryEdit35.Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_records_well_formed : OnRange (fun i => recordWellFormed i=true) 0 821520 :=
  rangeTest_sound (l := 0) (count := 821520) (by native_decide)
theorem full_five_conflicts : ∀ i : Fin 243, graph5At i.val=conflicts 5 i.val := by native_decide
#print axioms all_records_well_formed
#print axioms full_five_conflicts
end TernaryEdit35.Fast
