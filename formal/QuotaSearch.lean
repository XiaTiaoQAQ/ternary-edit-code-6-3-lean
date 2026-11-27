import Quota

namespace TernaryEdit35

theorem drop_met {g : Nat → Nat} {p m : Nat} {qs : List Quota}
    (h : Excluded g p qs) : Excluded g p ((m,0)::qs) :=
  fun C hp hi hm => h C hp hi (fun q hq => hm q (.tail _ hq))

theorem empty_quota {g : Nat → Nat} {p m k : Nat} {qs : List Quota}
    (h : p &&& m = 0) : Excluded g p ((m,k+1)::qs) :=
  quota_insufficient (.head _) (by
    rw [h]
    intro C hp hi
    exact Nat.le_trans (empty_bound g C hp hi) (Nat.zero_le _))

/-- The vertex choice is an arbitrary hint. Correctness is independent of the hint
and of the fuel. Running out of fuel makes a certificate fail. -/
def scan (g pick : Nat → Nat) : Nat → Nat → List Quota → Bool
  | 0, _, _ => false
  | _+1, _, [] => false
  | f+1, p, (m,0)::qs => scan g pick f p qs
  | f+1, p, (m,k+1)::qs =>
    let a := p &&& m
    if a == 0 then true else
    let v := pick a
    let goals := (m,k+1)::qs
    scan g pick f (without p (1 <<< v)) goals &&
    scan g pick f (without p (g v)) (consume goals v)

theorem scan_sound (g pick : Nat → Nat) (f p : Nat) (qs : List Quota)
    (h : scan g pick f p qs = true) : Excluded g p qs := by
  induction f generalizing p qs with
  | zero => simp [scan] at h
  | succ f ih =>
    cases qs with
    | nil => simp [scan] at h
    | cons q qs =>
      obtain ⟨m,k⟩ := q
      cases k with
      | zero => exact drop_met (ih _ _ h)
      | succ k =>
        by_cases hz : p &&& m = 0
        · exact empty_quota hz
        · simp only [scan, beq_iff_eq, hz, if_false, Bool.and_eq_true] at h
          exact quota_split (ih _ _ h.1) (ih _ _ h.2)

/-- A packed row table uses exactly 'width' bits per row. -/
def packedRow (rows width i : Nat) : Nat :=
  (rows >>> (width*i)) &&& (2^width-1)

/-- Isolate a candidate bit and look up its position by a small perfect hash. -/
def lowIndex (lut modulus bits p : Nat) : Nat :=
  let isolated := p ^^^ (p &&& (p-1))
  packedRow lut bits (isolated % modulus)

end TernaryEdit35
