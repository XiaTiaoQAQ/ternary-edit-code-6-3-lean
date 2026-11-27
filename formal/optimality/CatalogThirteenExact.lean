import CatalogExactLogic
import CatalogShapeChecks
import CompiledCatalog13
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0

/-- A code is identified with its set of words. Every admissible size-thirteen set has exactly one row. -/
theorem exact_thirteen_lookup {C : List Word} (hc : Admissible 5 C) (sz : C.length=13) :
    ∃ i : Fin 821520, record13 i.val=codeBits C ∧
      ∀ j : Fin 821520, record13 j.val=codeBits C → j=i :=
  exactly_listed_by_coverage compiled_five_size_thirteen all_records_well_formed hc sz

/-- Every row, including its decoded word list, represents an admissible size-thirteen code. -/
theorem each_stored_thirteen (i : Fin 821520) :
    let C := (recordWords i.val).map (wordAt 5)
    Admissible 5 C ∧ C.length=13 ∧ codeBits C=record13 i.val :=
  stored_code_sound full_five_conflicts (all_records_well_formed i.val (Nat.zero_le _) i.isLt)

theorem exact_thirteen_cover {C : List Word} (hc : Admissible 5 C) (sz : C.length=13) :
    Listed reg13.entries (codeBits C) := by
  obtain ⟨i,eq,_⟩ := exact_thirteen_lookup hc sz
  refine ⟨record13 i.val,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,?_⟩
  rw [←eq]
  simp

#print axioms exact_thirteen_lookup
#print axioms each_stored_thirteen
end TernaryEdit35.Fast
