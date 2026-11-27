import GridRegistry

namespace TernaryEdit35

/-- A node specifies the domain to branch on and the subproof for each live choice. -/
structure GridNode where
  position : Nat
  children : List (Nat × Nat)

def subproof (children : List (Nat × Nat)) (v : Nat) :=
  (children.find? (fun p => p.1==v)).map Prod.snd

def hasEmpty (ds : List Domain) := ds.any (fun d => d.choices==0)

theorem no_empty_live {ds : List Domain} {x : Cell → Nat} (h : Live ds x) : hasEmpty ds=false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨d,hd,empty⟩ := List.any_eq_true.mp he
  have bit := h d hd
  simp only [beq_iff_eq] at empty
  simp [empty] at bit

def walkGrid (r : Support) (pick : Nat → Nat) (nodes : Nat → GridNode) (bits : Nat) :
    Nat → Nat → List Domain → Bool
  | 0,_,_ => false
  | f+1,id,ds =>
    let node := nodes id
    match ds[node.position]? with
    | none => false
    | some d =>
      let rest := ds.filter (fun q => q.cell != d.cell)
      allBits pick (fun v =>
        let rem := rest.map (prune r d.cell v)
        if hasEmpty rem then true else
          match subproof node.children v with
          | none => false
          | some j => walkGrid r pick nodes bits f j rem) bits d.choices

theorem walkGrid_sound (r : Support) (pick : Nat → Nat) (nodes : Nat → GridNode) (bits f id : Nat)
    (ds : List Domain) (ok : walkGrid r pick nodes bits f id ds=true) :
    ∀ x, Composable r x → Live ds x → False := by
  induction f generalizing id ds with
  | zero => simp [walkGrid] at ok
  | succ f ih =>
    intro x comp live
    cases dfn : ds[(nodes id).position]? with
    | none => simp [walkGrid,dfn] at ok
    | some d =>
      have mem : d∈ds := List.getElem?_mem dfn
      let rest := ds.filter (fun q => q.cell != d.cell)
      have rem : Live (rest.map (prune r d.cell (x d.cell))) x :=
        prune_live comp (fun q hq => live q (List.mem_filter.mp hq).1) d.cell
      simp only [walkGrid,dfn] at ok
      have claim := allBits_sound _ _ _ _ ok (live d mem)
      change (if hasEmpty (rest.map (prune r d.cell (x d.cell))) then true else
        match subproof (nodes id).children (x d.cell) with
        | none => false
        | some j => walkGrid r pick nodes bits f j (rest.map (prune r d.cell (x d.cell)))) = true at claim
      rw [no_empty_live rem] at claim
      cases hsub : subproof (nodes id).children (x d.cell) with
      | none => simp [hsub] at claim
      | some j =>
        exact ih j _ (by simpa [hsub] using claim) x comp rem

end TernaryEdit35
