import PackedLimit

namespace TernaryEdit35
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Move selected bit positions by `shift`; `keep` describes the destinations that read without shifting. -/
structure MoveBits where
  keep : Nat
  shift : Nat

def moved (s : MoveBits) (p : Nat) : Nat := (p &&& s.keep) ||| without (p <<< s.shift) s.keep

def sourceBit (s : MoveBits) (j : Nat) : Option Nat :=
  if s.keep.testBit j then some j else if s.shift ≤ j then some (j-s.shift) else none

def looked (p : Nat) : Option Nat → Bool
  | none => false
  | some j => p.testBit j

theorem moved_bit (s : MoveBits) (p j : Nat) :
    (moved s p).testBit j = looked p (sourceBit s j) := by
  cases h : s.keep.testBit j <;> by_cases le : s.shift ≤ j <;>
    simp [h,le,moved,sourceBit,looked,Nat.testBit_and,Nat.testBit_or,without_testBit,Nat.testBit_shiftLeft]

/-- Moves are stored with the last one first. -/
def spreadWith : List MoveBits → Nat → Nat
  | [], p => p
  | s::ss, p => moved s (spreadWith ss p)

def originalBit : List MoveBits → Nat → Option Nat
  | [], j => some j
  | s::ss, j => (sourceBit s j).bind (originalBit ss)

theorem spread_bit (moves : List MoveBits) (p j : Nat) :
    (spreadWith moves p).testBit j = looked p (originalBit moves j) := by
  induction moves generalizing j with
  | nil => rfl
  | cons a t ih =>
    rw [spreadWith,moved_bit,originalBit]
    cases h : sourceBit a j with
    | none => rfl
    | some i => exact ih i

theorem guard_digit {f : Nat → Nat} {width n i d value units : Nat}
    (enc : numeral (2^(n+1)) f 0 width=value)
    (unit : numeral (2^(n+1)) (fun _ => 1) 0 width=units)
    (bound : ∀ j, f j < 2^n) (den : d≤2^n) (idx : i<width)
    (on : (value+(2^n-d)*units).testBit ((n+1)*i+n) = true) : d≤f i := by
  let h := 2^n-d
  have const : numeral (2^(n+1)) (fun _ => h) 0 width = h*units := by
    simpa [unit] using numeral_scale (2^(n+1)) h (fun _ => 1) 0 width
  have enc' : numeral (2^(n+1)) (fun j => f j+h) 0 width = value+h*units := by
    rw [numeral_add,enc,const]
  have dig := read_numeral (2^(n+1)) (Nat.pow_pos (by decide)) (fun j => f j+h) 0 width i (by
    intro j
    have v := bound j
    dsimp [h]
    rw [Nat.pow_succ]
    omega) idx
  rw [enc',Nat.zero_add] at dig
  have bit : ((value+h*units) / (2^(n+1))^i % (2^(n+1))).testBit n = true := by
    rw [Nat.testBit_mod_two_pow,← Nat.pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    simpa [h] using on
  rw [dig] at bit
  apply Nat.le_of_not_gt
  intro neg
  have small : f i+h < 2^n := by dsimp [h]; omega
  rw [Nat.testBit_lt_two_pow small] at bit
  contradiction

def wideCoverOK (moves : List MoveBits) (p value units d n : Nat) :=
  let live := spreadWith moves p &&& units
  live &&& ((value+(2^n-d)*units) >>> n) == live

theorem wide_cover_bound {g : Nat → Nat} {width n value limit k p d units} (moves : List MoveBits)
    (route : ∀ i, i<width → originalBit moves ((n+1)*i)=some i)
    (unit : numeral (2^(n+1)) (fun _ => 1) 0 width=units)
    (marks : ∀ i, i<width → units.testBit ((n+1)*i)=true)
    (lim : PackedLimit g (2^(n+1)) width value limit)
    (prec : limit<2^n) (den : d≤2^n) (cap : limit<d*(k+1)) (sz : p < 2^width)
    (hit : wideCoverOK moves p value units d n = true) : AtMost g p k := by
  apply packed_bound lim (by rw [Nat.pow_succ]; omega) cap sz
  apply List.all_eq_true.mpr
  intro i hi
  have idx := List.mem_range.mp hi
  cases hb : p.testBit i with
  | false => simp [hb]
  | true =>
    simp only [hb,Bool.not_true,Bool.false_or,decide_eq_true_eq]
    obtain ⟨f,enc,bound,_⟩ := lim
    have dig := read_numeral (2^(n+1)) (Nat.pow_pos (by decide)) f 0 width i (fun j => by
      have hh := bound j; rw [Nat.pow_succ]; omega) idx
    rw [enc,Nat.zero_add] at dig
    rw [dig]
    apply guard_digit enc unit (fun j => Nat.lt_of_le_of_lt (bound j) prec) den idx
    have eq := congrArg (fun z : Nat => z.testBit ((n+1)*i)) (beq_iff_eq.mp hit)
    have live : (spreadWith moves p).testBit ((n+1)*i) = true := by rw [spread_bit,route i idx]; exact hb
    change ((spreadWith moves p &&& units) &&& ((value + (2^n-d)*units) >>> n)).testBit ((n+1)*i) = (spreadWith moves p &&& units).testBit ((n+1)*i) at eq
    simp only [Nat.testBit_and,live,marks i idx,Bool.true_and,Nat.testBit_shiftRight] at eq
    simpa [Nat.add_comm] using eq

end TernaryEdit35
