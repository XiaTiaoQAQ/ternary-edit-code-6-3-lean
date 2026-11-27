import CoverProof

namespace TernaryEdit35

def countIn (mask : Nat) (C : List Nat) : Nat := (C.filter (fun i => mask.testBit i)).length

def Quota := Nat × Nat

def Meets (qs : List Quota) (C : List Nat) : Prop :=
  ∀ q ∈ qs, q.2 ≤ countIn q.1 C

def Excluded (g : Nat → Nat) (p : Nat) (qs : List Quota) : Prop :=
  ∀ C, Packing g C → Inside p C → Meets qs C → False

theorem Packing.filter {g : Nat → Nat} {C : List Nat} (h : Packing g C) (f : Nat → Bool) :
    Packing g (C.filter f) :=
  ⟨h.nodup.sublist (List.filter_sublist _), fun a ha b hb hn =>
    h.compatible a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hn⟩

theorem countIn_erase {C : List Nat} {v : Nat} (hv : v ∈ C) (m : Nat) :
    countIn m C = countIn m (C.erase v) + (if m.testBit v then 1 else 0) := by
  have he := ((List.perm_cons_erase hv).filter (fun i => m.testBit i)).length_eq
  cases h : m.testBit v <;> simpa [countIn, List.filter_cons, h] using he

def consume (qs : List Quota) (v : Nat) : List Quota :=
  qs.map fun (m,k) => (m, if m.testBit v then k-1 else k)

theorem consume_meets {C : List Nat} {v : Nat} {qs : List Quota}
    (hv : v ∈ C) (hq : Meets qs C) : Meets (consume qs v) (C.erase v) := by
  intro q hqmem
  obtain ⟨⟨m,k⟩,hm,rfl⟩ := List.mem_map.mp hqmem
  have h := hq (m,k) hm
  change k ≤ countIn m C at h
  rw [countIn_erase hv] at h
  change (if m.testBit v then k-1 else k) ≤ countIn m (C.erase v)
  cases hb : m.testBit v <;> simp [hb] at h ⊢ <;> omega

theorem quota_split {g : Nat → Nat} {p v : Nat} {qs : List Quota}
    (skip : Excluded g (without p (1 <<< v)) qs)
    (take : Excluded g (without p (g v)) (consume qs v)) : Excluded g p qs := by
  intro C hp hin hm
  by_cases hv : v ∈ C
  · apply take (C.erase v) (hp.erase _) _ (consume_meets hv hm)
    intro i hi
    have hmem := List.mem_of_mem_erase hi
    have ne : v ≠ i := fun e => hp.nodup.not_mem_erase (e ▸ hi)
    simp [without_testBit, hin _ hmem, hp.compatible v hv i hmem ne]
  · apply skip C hp _ hm
    intro i hi
    have ne : v ≠ i := fun e => hv (e ▸ hi)
    simp [without_testBit, Nat.one_shiftLeft, Nat.testBit_two_pow, ne, hin i hi]

theorem quota_insufficient {g : Nat → Nat} {p m k : Nat} {qs : List Quota}
    (hq : (m,k+1) ∈ qs) (h : AtMost g (p &&& m) k) : Excluded g p qs := by
  intro C hp hin hm
  have hl := hm (m,k+1) hq
  have hu := h _ (hp.filter (fun i => m.testBit i)) (by
    intro i hi
    have ⟨ha,hb⟩ := List.mem_filter.mp hi
    simp [Nat.testBit_and, hin i ha, hb])
  exact (Nat.not_succ_le_self k) (Nat.le_trans hl hu)

end TernaryEdit35
