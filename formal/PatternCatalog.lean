import GroupSearch

namespace TernaryEdit35

theorem mask_perm {a b : List Nat} (p : a.Perm b) : asMask a = asMask b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simpa only [asMask_bit] using p.mem_iff (a := i)

theorem asMask_erase {C : List Nat} {v : Nat} (h : v ∈ C) :
    asMask C = (1 <<< v) ||| asMask (C.erase v) :=
  mask_perm (List.perm_cons_erase h)

/-- Exact-size subsets in a cell. Positions are considered from high to low. -/
def patterns (g : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, 0, _ => [0]
  | 0, _+1, _ => []
  | _+1, 0, _ => [0]
  | f+1, k+1, a =>
    if a=0 then [] else
    let rest := without a (1 <<< f)
    if a.testBit f then
      ((patterns g f k (without rest (g f))).map (fun s => (1 <<< f) ||| s)) ++
        patterns g f (k+1) rest
    else patterns g f (k+1) rest

theorem patterns_complete (g : Nat → Nat) (f k a : Nat) (C : List Nat)
    (hp : Packing g C) (hi : Inside a C) (max : ∀ v ∈ C, v < f) (hsize : C.length = k) :
    asMask C ∈ patterns g f k a := by
  induction f generalizing k a C with
  | zero =>
    cases C with
    | nil => subst k; simp [asMask,patterns]
    | cons v vs => have := max v (.head _); omega
  | succ f ih =>
    cases k with
    | zero =>
      have eq : C = [] := List.length_eq_zero.mp hsize
      subst C; simp [asMask,patterns]
    | succ k =>
      have nz : a ≠ 0 := by
        intro e
        subst a
        have := empty_bound g C hp hi
        omega
      let rest := without a (1 <<< f)
      have rest_bit {i : Nat} (hm : i ∈ C) (hn : f ≠ i) : rest.testBit i = true := by
        simp [rest,without_testBit,Nat.one_shiftLeft,Nat.testBit_two_pow,hn,hi i hm]
      by_cases included : f ∈ C
      · have on := hi f included
        have small := ih k (without rest (g f)) (C.erase f) (hp.erase f) (by
          intro i mem
          have prev := List.mem_of_mem_erase mem
          have ne : f ≠ i := fun e => hp.nodup.not_mem_erase (e ▸ mem)
          simp [without_testBit,rest_bit prev ne,hp.compatible f included i prev ne]) (by
          intro i mem
          have lt := max i (List.mem_of_mem_erase mem)
          have ne : f ≠ i := fun e => hp.nodup.not_mem_erase (e ▸ mem)
          omega) (by rw [List.length_erase_of_mem included,hsize]; omega)
        simp only [patterns,nz,if_false,on,if_true,List.mem_append,List.mem_map]
        exact Or.inl ⟨_,small,(asMask_erase included).symm⟩
      · have tail := ih (k+1) rest C hp (fun i hm => rest_bit hm (fun e => included (e ▸ hm))) (by
          intro i hm
          have lt := max i hm
          have ne : f ≠ i := fun e => included (e ▸ hm)
          omega) hsize
        cases on : a.testBit f <;> simp [patterns,nz,on,rest] at tail ⊢ <;> simp_all

end TernaryEdit35
