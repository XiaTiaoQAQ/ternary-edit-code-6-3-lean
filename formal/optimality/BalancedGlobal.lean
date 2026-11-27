import AllMatrixCoverage
import Graph6Valid
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem no_balanced_of_representatives
    (exclude : ∀ j : Fin 80,matrixBound (repMatrix j))
    {C : List Word} (hc : Admissible 6 C) (rows : ∀ a,headCount a C=12)
    (cols : ∀ a,headCount a (C.map List.reverse)=12) : False := by
  let n := fun (c : Cell) => countAt c C
  have r (a : Symbol) : n (mkCell a 0)+n (mkCell a 1)+n (mkCell a 2)=12 :=
    (row_sum_cells a hc.lengths).trans (rows a)
  have l (a : Symbol) : n (mkCell 0 a)+n (mkCell 1 a)+n (mkCell 2 a)=12 :=
    (col_sum_cells a hc.lengths).trans (cols a)
  have sm (a b : Symbol) : n (mkCell a b)≤6 := by
    change countAt (mkCell a b) C≤6
    rw [countAt_suffix a b hc.lengths]
    exact endpoint_cell_bound hc a b (by rw [rows];exact Nat.le_refl _)
  let a : Fin 7 := ⟨n 0,Nat.lt_succ_of_le (sm 0 0)⟩
  let b : Fin 7 := ⟨n 1,Nat.lt_succ_of_le (sm 0 1)⟩
  let d : Fin 7 := ⟨n 3,Nat.lt_succ_of_le (sm 1 0)⟩
  let e : Fin 7 := ⟨n 4,Nat.lt_succ_of_le (sm 1 1)⟩
  let p := quadMatrix a.val b.val d.val e.val
  have h0 : n 0+n 1+n 2=12 := r 0
  have h1 : n 3+n 4+n 5=12 := r 1
  have h2 : n 6+n 7+n 8=12 := r 2
  have l0 : n 0+n 3+n 6=12 := l 0
  have l1 : n 1+n 4+n 7=12 := l 1
  have actual (c : Cell) : fromMatrix p c=n c := by
    have cases : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 :=
      (by decide : ∀ c : Cell, c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8) c
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · change 12-n 0-n 1=n 2
      omega
    · rfl
    · rfl
    · change 12-n 3-n 4=n 5
      omega
    · change 12-n 0-n 3=n 6
      omega
    · change 12-n 1-n 4=n 7
      omega
    · change 12-(12-n 0-n 3)-(12-n 1-n 4)=n 8
      omega
  have valid : ValidSquare p := by
    constructor
    · intro c
      rw [actual c]
      have back : mkCell (cfirst c) (clast c)=c :=
        (by decide : ∀ c : Cell,mkCell (cfirst c) (clast c)=c) c
      exact back ▸ sm (cfirst c) (clast c)
    · exact ⟨fun a => by simpa only [actual] using r a, fun a => by simpa only [actual] using l a⟩
  let f := bestFrame a b d e
  let j := bestRep a b d e
  have chosen : framedMatrix p f=repMatrix j := coversAll a b d e valid
  let D := C.map (movedWord f)
  have hd := frame_legal f hc
  apply exclude j (D.map index) (smaller_graph_packing graph6_valid hd).1
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
    exact word_index6 (hd.lengths w hw)
  · intro c
    rw [←chosen,←countAt_middle]
    have lookup : fromMatrix (framedMatrix p f) c=fromMatrix p (backCell f c) := by
      simp [fromMatrix,framedMatrix,Array.getElem?_ofFn,c.isLt]
    exact (cells_moved f c hc.lengths).trans ((actual (backCell f c)).symm.trans lookup.symm)

#print axioms no_balanced_of_representatives
end TernaryEdit35.Fast
