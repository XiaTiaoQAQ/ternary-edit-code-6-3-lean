import Graph5
namespace TernaryEdit35
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
def intersectPatterns (pick takeMask : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,_,p => p
  | n+1,m,p =>
    if m=0 then p else
    let v := pick m
    if m.testBit v then intersectPatterns pick takeMask n (without m (1<<<v)) (p &&& takeMask v) else p

theorem intersection_live {pick masks : Nat → Nat} (n : Nat) {a p j : Nat} (on : p.testBit j=true)
    (survives : ∀ v, a.testBit v=true → (masks v).testBit j=true) :
    (intersectPatterns pick masks n a p).testBit j=true := by
  induction n generalizing a p with
  | zero => exact on
  | succ n ih =>
    simp only [intersectPatterns]
    split
    · exact on
    · split
      next bit =>
        apply ih
        · simp [Nat.testBit_and,on,survives _ bit]
        · intro u h
          simp only [without_testBit,Bool.and_eq_true] at h
          exact survives u h.1
      next => exact on
end TernaryEdit35
