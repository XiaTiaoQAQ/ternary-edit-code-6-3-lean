import QuotaSearch

namespace TernaryEdit35

abbrev Cell := Fin 9
structure Domain where
  cell : Cell
  choices : Nat
deriving Repr

abbrev Support := Cell → Nat → Cell → Nat

def Composable (r : Support) (x : Cell → Nat) : Prop :=
  ∀ a b, a ≠ b → (r a (x a) b).testBit (x b) = true

def Live (ds : List Domain) (x : Cell → Nat) : Prop :=
  ∀ d ∈ ds, d.choices.testBit (x d.cell) = true

def prune (r : Support) (c : Cell) (v : Nat) (d : Domain) : Domain :=
  if c=d.cell then d else ⟨d.cell, d.choices &&& r c v d.cell⟩

theorem prune_live {r : Support} {x : Cell → Nat} (h : Composable r x)
    {ds : List Domain} (hi : Live ds x) (c : Cell) :
    Live (ds.map (prune r c (x c))) x := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  by_cases e : c=u.cell
  · simpa [prune,e] using hi u hu
  · simp [prune,e,Nat.testBit_and,hi u hu,h c u.cell e]

def allBits (pick : Nat → Nat) (check : Nat → Bool) : Nat → Nat → Bool
  | 0, p => p == 0
  | f+1, p =>
    if p == 0 then true else
    let v := pick p
    check v && allBits pick check f (without p (1 <<< v))

theorem allBits_sound (pick : Nat → Nat) (check : Nat → Bool) (f p : Nat)
    (h : allBits pick check f p = true) {i : Nat} (hi : p.testBit i = true) : check i = true := by
  induction f generalizing p with
  | zero =>
    simp [allBits] at h
    simp [h] at hi
  | succ f ih =>
    by_cases he : p=0
    · simp [he] at hi
    · simp only [allBits,beq_iff_eq,he,if_false,Bool.and_eq_true] at h
      by_cases eq : pick p=i
      · simpa [eq] using h.1
      · exact ih _ h.2 (by simp [without_testBit,Nat.one_shiftLeft,Nat.testBit_two_pow,eq,hi])

def chooseLowest (p : Nat) : Nat := (p ^^^ (p &&& (p-1))).log2

/-- order is any permutation of the domains, so its cost heuristic is independent of soundness. -/
def grid (r : Support) (pick : Nat → Nat) (order : List Domain → List Domain)
    (capacity : Nat) : Nat → List Domain → Bool
  | 0, _ => false
  | f+1, ds =>
    match order ds with
    | [] => false
    | d::rest => allBits pick (fun v =>
        let ws := rest.map (prune r d.cell v)
        if ws.any (fun a => a.choices == 0) then true else grid r pick order capacity f ws
      ) capacity d.choices

theorem grid_sound (r : Support) (pick : Nat → Nat) (order : List Domain → List Domain)
    (perm : ∀ ds, (order ds).Perm ds) (capacity : Nat) (f : Nat) (ds : List Domain)
    (ok : grid r pick order capacity f ds = true) : ∀ x, Composable r x → Live ds x → False := by
  induction f generalizing ds with
  | zero => simp [grid] at ok
  | succ f ih =>
    intro x hx live
    have ord : Live (order ds) x := fun d hd => live d ((perm ds).mem_iff.mp hd)
    cases ho : order ds with
    | nil => simp [grid,ho] at ok
    | cons d rs =>
      rw [ho] at ord
      simp only [grid,ho] at ok
      have h := allBits_sound _ _ _ _ ok (ord d (.head _))
      let rem := rs.map (prune r d.cell (x d.cell))
      have tail : Live rem x := prune_live hx (fun d' hd => ord d' (.tail _ hd)) d.cell
      by_cases e : rem.any (fun a => a.choices == 0) = true
      · obtain ⟨z,hz,he⟩ := List.any_eq_true.mp e
        have hb := tail z hz
        simp only [beq_iff_eq] at he
        simp [he] at hb
      · apply ih rem _ x hx tail
        change (if rem.any (fun a => a.choices == 0) then true else grid r pick order capacity f rem) = true at h
        simpa [e] using h

end TernaryEdit35
