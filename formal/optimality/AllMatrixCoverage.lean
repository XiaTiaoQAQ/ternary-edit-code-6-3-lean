import MatrixCover0
import MatrixCover1
import MatrixCover2
import MatrixCover3
import MatrixCover4
import MatrixCover5
import MatrixCover6
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem coversAll (a : Fin 7) : CoverageAt a := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := (by decide : ∀ v : Fin 7, v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6) a
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverRow0
  · exact coverRow1
  · exact coverRow2
  · exact coverRow3
  · exact coverRow4
  · exact coverRow5
  · exact coverRow6
#print axioms coversAll
end TernaryEdit35.Fast
