import FrameFinite
namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem countAt_suffix (a b : Symbol) {C : List Word} (h : ∀ w∈C,w.length=6) :
    countAt (mkCell a b) C = headCount b ((tails a C).map List.reverse) := by
  induction C with
  | nil => rfl
  | cons w ws ih =>
    have ih' := ih (fun i hi => h i (.tail _ hi))
    have hw := indicator_tail a b (h w (.head _))
    cases w with
    | nil => have := h [] (.head _);contradiction
    | cons s t =>
      by_cases p : a=s
      · subst s
        by_cases q : t.getLast?=some b <;>
          simp [countAt,hw,fromFive,flag,tails,headCount,List.filter_cons,q,Nat.add_comm] at ih' ⊢ <;> omega
      · simp [countAt,hw,fromFive,flag,tails,headCount,List.filter_cons,p,Ne.symm p] at ih' ⊢
        exact ih'

theorem row_sum_cells (a : Symbol) {C : List Word} (h : ∀ w∈C,w.length=6) :
    countAt (mkCell a 0) C + countAt (mkCell a 1) C + countAt (mkCell a 2) C = headCount a C := by
  rw [countAt_suffix a 0 h,countAt_suffix a 1 h,countAt_suffix a 2 h]
  have lens : ∀ w∈(tails a C).map List.reverse,w.length=5 := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    have n := h (a::t) (prefixed_tail_mem ht)
    simpa using n
  simpa only [List.length_map,tails_length] using head_sum (n := 4) lens

theorem frame_legal (f : Fin 12) {C : List Word} (hc : Admissible 6 C) : Admissible 6 (C.map (movedWord f)) := by
  have renamed := hc.relabel (alphabetPerm (permNumber f)) (alphabetPerm (invPerm (permNumber f)))
    (alphabet_inverse (permNumber f))
  by_cases h : f.val<6
  · have eq : movedWord f=List.map (alphabetPerm (permNumber f)) := funext (fun w => by simp [movedWord,h])
    rw [eq]
    exact renamed
  · have eq : movedWord f=List.reverse ∘ List.map (alphabetPerm (permNumber f)) := funext (fun w => by simp [movedWord,h])
    rw [eq,←List.map_map]
    exact renamed.revWords

theorem cells_moved (f : Fin 12) (c : Cell) {C : List Word} (lengths : ∀ w∈C,w.length=6) :
    countAt c (C.map (movedWord f))=countAt (backCell f c) C := by
  induction C with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,countAt,cells_moved_word f c (lengths w (.head _)),
      ih (fun v hv => lengths v (.tail _ hv))]

theorem col_sum_cells (a : Symbol) {C : List Word} (lengths : ∀ w∈C,w.length=6) :
    countAt (mkCell 0 a) C + countAt (mkCell 1 a) C + countAt (mkCell 2 a) C =
      headCount a (C.map List.reverse) := by
  have rev (w : Word) : movedWord 6 w=w.reverse := by
    have n : ¬((6 : Fin 12).val<6) := by decide
    have eq : alphabetPerm (permNumber 6)=id := funext (by decide : ∀ a : Symbol, alphabetPerm (permNumber 6) a=id a)
    simp only [movedWord,if_neg n,eq,List.map_id]
  have revLen : ∀ w∈C.map (movedWord 6),w.length=6 := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    simpa only [rev,List.length_reverse] using lengths v hv
  have swap (a b : Symbol) : backCell 6 (mkCell a b) = mkCell b a :=
    (by decide : ∀ a b : Symbol,backCell 6 (mkCell a b)=mkCell b a) a b
  have h := row_sum_cells a revLen
  simp only [cells_moved 6 _ lengths,swap] at h
  simpa only [show movedWord 6=List.reverse from funext rev] using h

end TernaryEdit35
