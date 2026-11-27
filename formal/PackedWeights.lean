import Fractional

namespace TernaryEdit35

/-- Coefficients in successive radix positions, indexed starting at 'off'. -/
def numeral (base : Nat) (f : Nat → Nat) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f off + base*numeral base f (off+1) n

theorem numeral_congr {base off n : Nat} {f h : Nat → Nat}
    (e : ∀ i, f i = h i) : numeral base f off n = numeral base h off n := by rw [funext e]

theorem numeral_add (base : Nat) (f h : Nat → Nat) (off n : Nat) :
    numeral base (fun i => f i + h i) off n = numeral base f off n + numeral base h off n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => simp [numeral,ih,Nat.mul_add]; omega

theorem numeral_scale (base w : Nat) (f : Nat → Nat) (off n : Nat) :
    numeral base (fun i => w*f i) off n = w*numeral base f off n := by
  induction n generalizing off with
  | zero => simp [numeral]
  | succ n ih => simp [numeral,ih,Nat.mul_add,Nat.mul_left_comm]

theorem numeral_zero (base off n : Nat) : numeral base (fun _ => 0) off n = 0 := by
  induction n generalizing off <;> simp [numeral, *]

theorem read_numeral (b : Nat) (pos : 0<b) (f : Nat → Nat) (off n j : Nat)
    (digits : ∀ i, f i<b) (loc : j<n) : numeral b f off n / b^j % b = f (off+j) := by
  induction j generalizing off n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [numeral,Nat.add_mod,Nat.mod_eq_of_lt (digits off)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [numeral,Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (digits off),Nat.zero_add,ih (off+1) n (by omega)]
      congr 1; omega

theorem numeral_basis (b v off n : Nat) : numeral b (fun i => if i=v then 1 else 0) off n =
    (if off ≤ v ∧ v < off+n then b^(v-off) else 0) := by
  induction n generalizing off with
  | zero => simp [numeral, show ¬(off≤v ∧ v<off) from by omega]
  | succ n ih =>
    rw [numeral,ih]
    by_cases eq : off=v
    · subst v
      have lo : ¬(off+1≤off ∧ off<off+1+n) := by omega
      have hi : off≤off ∧ off<off+(n+1) := by omega
      simp [lo,hi]
    · by_cases h : off+1≤v ∧ v<off+1+n
      · have h' : off≤v ∧ v<off+(n+1) := by omega
        have sub : v-off = (v-(off+1))+1 := by omega
        simp [eq,h,h',sub,Nat.pow_succ']
      · have h' : ¬(off≤v ∧ v<off+(n+1)) := by omega
        simp [eq,h,h']

def sparseNumeral (b : Nat) (xs : List Nat) := (xs.map (fun x => b^x)).sum

theorem sparse_numeral {xs : List Nat} (b n : Nat) (nd : xs.Nodup) (bound : ∀ i ∈ xs, i<n) :
    sparseNumeral b xs = numeral b (fun i => if i ∈ xs then 1 else 0) 0 n := by
  induction xs with
  | nil => simp [sparseNumeral,numeral_zero]
  | cons x xs ih =>
    have notin := (List.pairwise_cons.mp nd).1
    have val := ih (List.pairwise_cons.mp nd).2 (fun i hi => bound i (.tail _ hi))
    have eq (i : Nat) : (if i∈x::xs then 1 else 0) =
        (if i=x then 1 else 0) + (if i∈xs then 1 else 0) := by
      by_cases e : i=x
      · subst i
        have hn : x ∉ xs := fun hx => notin x hx rfl
        simp [hn]
      · simp [e]
    rw [numeral_congr eq,numeral_add,numeral_basis]
    have hx := bound x (.head _)
    simp [sparseNumeral,hx] at val ⊢
    omega

end TernaryEdit35
