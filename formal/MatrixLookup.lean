import Registry

namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def selectBits (mask yes no : Nat) := (mask &&& yes) ||| without no mask

theorem selectBits_at (m yes no j : Nat) : (selectBits m yes no).testBit j =
    (if m.testBit j then yes.testBit j else no.testBit j) := by
  cases h : m.testBit j <;> simp [selectBits,Nat.testBit_and,Nat.testBit_or,without_testBit,h]

/-- A parallel exchange used to transpose a square table of bits. -/
structure Exchange where
  readAbove : Nat
  readBelow : Nat
  stride : Nat

def exchanged (s : Exchange) (p : Nat) :=
  selectBits s.readAbove (p >>> s.stride) (selectBits s.readBelow (p <<< s.stride) p)

def exchangeIndex (s : Exchange) (j : Nat) : Option Nat :=
  if s.readAbove.testBit j then some (s.stride+j)
  else if s.readBelow.testBit j then (if s.stride≤j then some (j-s.stride) else none)
  else some j

def optionalBit (p : Nat) : Option Nat → Bool
  | some i => p.testBit i
  | none => false

theorem exchange_index (s : Exchange) (p j : Nat) :
    (exchanged s p).testBit j = optionalBit p (exchangeIndex s j) := by
  cases a : s.readAbove.testBit j <;> cases b : s.readBelow.testBit j <;>
    by_cases k : s.stride≤j <;>
    simp [exchanged,selectBits_at,exchangeIndex,optionalBit,a,b,k,Nat.testBit_shiftLeft]

def transposeWith : List Exchange → Nat → Nat
  | [],p => p
  | s::ss,p => exchanged s (transposeWith ss p)

def readIndex : List Exchange → Nat → Option Nat
  | [],j => some j
  | s::ss,j => (exchangeIndex s j).bind (readIndex ss)

theorem transpose_index (ops : List Exchange) (p j : Nat) :
    (transposeWith ops p).testBit j = optionalBit p (readIndex ops j) := by
  induction ops generalizing j with
  | nil => rfl
  | cons a t ih =>
    rw [transposeWith,exchange_index,readIndex]
    cases h : exchangeIndex a j with
    | none => rfl
    | some i => exact ih i

theorem packedRow_bit (p w i : Nat) {j : Nat} (h : j<w) :
    (packedRow p w i).testBit j = p.testBit (w*i+j) := by
  simp [packedRow,Nat.testBit_and,Nat.testBit_shiftRight,h]

def patternAt (blocks : Nat → Nat) (i : Nat) := packedRow (blocks (i/128)) 128 (i%128)

/-- Checking one packed row per vertex per block suffices for all individual incidence bits. -/
theorem incidence_from_blocks (ops : List Exchange)
    (swaps : ∀ i j : Fin 128, readIndex ops (128*j.val+i.val) = some (128*i.val+j.val))
    (blocks words : Nat → Nat) {num i u : Nat} (hi : i<num) (hu : u<128)
    (row : ∀ b, b≤(num-1)/128 →
       packedRow (words u) 128 b = packedRow (transposeWith ops (blocks b)) 128 u) :
    (words u).testBit i = (patternAt blocks i).testBit u := by
  have ix : i%128<128 := Nat.mod_lt _ (by decide)
  have off : i/128≤(num-1)/128 := by omega
  have eq := congrArg (fun x : Nat => x.testBit (i%128)) (row (i/128) off)
  change (packedRow (words u) 128 (i/128)).testBit (i%128) = (packedRow (transposeWith ops (blocks (i/128))) 128 u).testBit (i%128) at eq
  simp only [packedRow_bit _ _ _ ix,transpose_index] at eq
  rw [show readIndex ops (128*u+i%128) = some (128*(i%128)+u) from swaps ⟨i%128,ix⟩ ⟨u,hu⟩] at eq
  simp only [optionalBit] at eq
  have back : 128*(i/128)+i%128=i := by omega
  rw [back] at eq
  simpa [patternAt,packedRow_bit _ _ _ hu] using eq

end TernaryEdit35
