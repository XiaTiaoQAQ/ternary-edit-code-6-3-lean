import FastTwinNum
import TwinChecks
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
theorem graph5_eq (v : Nat) : graph5At v=row5 v := by
  simp only [graph5At,graph5Bank,cache,Array.getElem?_ofFn];split <;> rfl

theorem cross_eq (a b : Symbol) (v : Nat) : crossRow a.val b.val v=interRow a b v := by
  rw [crossRow,interRow,show graph6At=row6 from funext graph6_eq]

theorem cross_lookup (a b : Nat) (v : Nat) :
    (crossBank a b)[v]?.getD (crossRow a b v)=crossRow a b v := by
  simp only [crossBank,cache,Array.getElem?_ofFn];split <;> rfl

theorem filter_eq (pick bans : Nat → Nat) (f m p : Nat) : filterRow pick bans f m p=removeRows pick bans f m p := by
  induction f generalizing m p with
  | zero => rfl
  | succ f ih => simp only [filterRow,removeRows,ih]

theorem direct_check_bound {m k cap : Nat} (ok : directCheck m k cap=true) {C : List Word}
    (hc : Admissible 6 C) (pins : rowPins 0 m (C.map index))
    (h1 : k≤headCount 1 C) : headCount 2 C≤cap := by
  apply checking_twin graph5_eq (x01 := cross01At) (x02 := cross02At) (x12 := cross12At)
    (pick := chooseLowest) ?_ ?_ ?_ ?_ hc pins h1
  · intro v
    exact (cross_lookup 0 1 v).trans (cross_eq 0 1 v)
  · intro v
    exact (cross_lookup 0 2 v).trans (cross_eq 0 2 v)
  · intro v
    exact (cross_lookup 1 2 v).trans (cross_eq 1 2 v)
  · simpa only [directCheck,twinCheck,filter_eq] using ok
#print axioms direct_check_bound
end TernaryEdit35.Fast
