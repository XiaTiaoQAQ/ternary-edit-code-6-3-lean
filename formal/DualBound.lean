import PlaneCover

namespace TernaryEdit35

def mass (s : List Nat) (C : List Nat) := (C.map (fun i => valueAt i s)).sum

def Limit (g : Nat → Nat) (s : List Nat) (k : Nat) : Prop :=
  ∀ C, Packing g C → mass s C ≤ k

theorem bucket_limit {g : Nat → Nat} {s : List Nat} {b w t : Nat}
    (hv : Bucket g b) (prec : w < 2^t) (val : weightedPlanes t w b = s) : Limit g s w := by
  intro C hp
  have mass_eq : mass s C = w * countIn b C := by
    clear hp
    induction C with
    | nil => simp [mass,countIn]
    | cons a C ih =>
      change valueAt a s + mass s C = _
      rw [ih,← val,value_weightedPlanes _ _ _ _ prec]
      cases eq : b.testBit a <;> simp [countIn,List.filter_cons,eq,Nat.mul_succ] <;> omega
  have h := bucket_bound hv _ (hp.filter (fun i => b.testBit i)) (fun _ hh => (List.mem_filter.mp hh).2)
  change countIn b C ≤ 1 at h
  simpa [mass_eq] using Nat.mul_le_mul_left w h

theorem limit_add {g : Nat → Nat} {a b c : List Nat} {k l : Nat}
    (ha : Limit g a k) (hb : Limit g b l) (hv : addPlanes a b 0 = c) :
    Limit g c (k+l) := by
  intro C hp
  have combine : mass c C = mass a C + mass b C := by
    clear hp
    induction C with
    | nil => simp [mass]
    | cons i C ih =>
      change valueAt i c + mass c C = (valueAt i a + mass a C) + (valueAt i b + mass b C)
      rw [ih,← hv,value_addPlanes]
      simp
      omega
  rw [combine]
  exact Nat.add_le_add (ha C hp) (hb C hp)

theorem limit_bound {g : Nat → Nat} {planes : List Nat} {p k d budget : Nat}
    (lim : Limit g planes budget) (upper : budget < d * (k+1))
    (hits : p &&& above p planes d = p) : AtMost g p k := by
  intro C hp hi
  have hl : d * C.length ≤ mass planes C := by
    clear hp
    induction C with
    | nil => simp [mass]
    | cons i C ih =>
      have on := hi i (.head _)
      have eq := congrArg (fun x : Nat => x.testBit i) hits
      have inside : (above p planes d).testBit i = true := by simpa [Nat.testBit_and,on] using eq
      have enough := (above_correct _ _ on _ _).mp inside
      have tail := ih (fun x hx => hi x (.tail _ hx))
      change d * (C.length+1) ≤ valueAt i planes + mass planes C
      rw [Nat.mul_succ]
      omega
  have hu := lim C hp
  apply Nat.le_of_not_gt
  intro hk
  have opp : d*(k+1) ≤ d*C.length := Nat.mul_le_mul_left d hk
  omega

end TernaryEdit35
