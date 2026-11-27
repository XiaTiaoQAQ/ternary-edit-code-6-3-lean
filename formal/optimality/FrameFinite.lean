import FrameBase
namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem indicator_tail (a b : Symbol) {w : Word} (hw : w.length=6) :
    indicator (mkCell a b) w=fromFive a b w := by
  have cached : ∀ i : Fin 729, ∀ a b : Symbol, indicator (mkCell a b) (wordAt 6 i.val) =
      fromFive a b (wordAt 6 i.val) := by decide
  simpa only [six_digit hw] using cached ⟨index w,word_index6 hw⟩ a b

theorem cells_moved_word (f : Fin 12) (c : Cell) {w : Word} (len : w.length=6) :
    indicator c (movedWord f w)=indicator (backCell f c) w := by
  have finite : ∀ f : Fin 12, ∀ i : Fin 729, cellOf (index (movedWord f (wordAt 6 i.val))) =
      (if f.val<6 then mkCell (alphabetPerm (permNumber f) (cfirst (cellOf i.val)))
        (alphabetPerm (permNumber f) (clast (cellOf i.val)))
       else mkCell (alphabetPerm (permNumber f) (clast (cellOf i.val)))
        (alphabetPerm (permNumber f) (cfirst (cellOf i.val)))) := by decide
  have pairs : ∀ f : Fin 12, ∀ c d : Cell,
      ((if f.val<6 then mkCell (alphabetPerm (permNumber f) (cfirst d)) (alphabetPerm (permNumber f) (clast d))
        else mkCell (alphabetPerm (permNumber f) (clast d)) (alphabetPerm (permNumber f) (cfirst d))) == c) =
      (d == backCell f c) := by decide
  have hh := finite f ⟨index w,word_index6 len⟩
  rw [six_digit len] at hh
  simpa only [indicator,hh] using pairs f c (cellOf (index w))


end TernaryEdit35
