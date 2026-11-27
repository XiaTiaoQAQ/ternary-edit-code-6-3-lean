import Fractional

namespace TernaryEdit35

def valueAt (i : Nat) : List Nat → Nat
  | [] => 0
  | a::xs => (a.testBit i).toNat + 2 * valueAt i xs

def carryPlane (b : Nat) : List Nat → List Nat
  | [] => if b=0 then [] else [b]
  | x::xs => (x ^^^ b) :: (if x &&& b == 0 then xs else carryPlane (x &&& b) xs)

theorem value_carry (i b : Nat) (xs : List Nat) :
    valueAt i (carryPlane b xs) = (b.testBit i).toNat + valueAt i xs := by
  induction xs generalizing b with
  | nil => by_cases hb : b=0 <;> simp [carryPlane,valueAt,hb]
  | cons x xs ih =>
    cases hb : x &&& b == 0 with
    | false =>
      simp only [carryPlane,hb,Bool.false_eq_true,if_false,valueAt,ih,Nat.testBit_and,Nat.testBit_xor]
      cases x.testBit i <;> cases b.testBit i <;> simp <;> omega
    | true =>
      have eq : x &&& b = 0 := beq_iff_eq.mp hb
      have hh := congrArg (fun w : Nat => w.testBit i) eq
      simp only [Nat.testBit_and,Nat.zero_testBit] at hh
      simp only [carryPlane,hb,if_true,valueAt,Nat.testBit_xor]
      cases hx : x.testBit i <;> cases hy : b.testBit i <;> simp_all <;> omega

def addPlanes : List Nat → List Nat → Nat → List Nat
  | [], y, c => carryPlane c y
  | x::xs, [], c => carryPlane c (x::xs)
  | x::xs, y::ys, c => (x ^^^ y ^^^ c) ::
      addPlanes xs ys ((x &&& y) ||| ((x ^^^ y) &&& c))

theorem value_addPlanes (i : Nat) (xs ys : List Nat) (c : Nat) :
    valueAt i (addPlanes xs ys c) = valueAt i xs + valueAt i ys + (c.testBit i).toNat := by
  induction xs generalizing ys c with
  | nil => simp [addPlanes,valueAt,value_carry,Nat.add_comm]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change valueAt i (carryPlane c (x::xs)) = valueAt i (x::xs) + 0 + (c.testBit i).toNat
      rw [value_carry]
      omega
    | cons y ys =>
      simp only [addPlanes,valueAt,ih,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> simp <;> omega

def weightedPlanes : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | t+1, w, b => (if w%2 = 1 then b else 0) :: weightedPlanes t (w/2) b

theorem value_weightedPlanes (i b t w : Nat) (hw : w < 2^t) :
    valueAt i (weightedPlanes t w b) = (if b.testBit i then w else 0) := by
  induction t generalizing w with
  | zero => have : w=0 := by simpa using hw
            subst w; simp [valueAt,weightedPlanes]
  | succ t ih =>
    have hw' : w/2 < 2^t := by rw [Nat.pow_succ] at hw; omega
    simp only [weightedPlanes,valueAt,ih (w/2) hw']
    by_cases h : w%2 = 1 <;> cases hx : b.testBit i <;> simp [h,hx] <;> omega

def totalPlanes (t : Nat) : List CoverTerm → List Nat
  | [] => []
  | x::xs => addPlanes (weightedPlanes t x.weight x.mask) (totalPlanes t xs) 0

theorem value_totalPlanes (i t : Nat) (ts : List CoverTerm) (hb : ∀ x ∈ ts, x.weight < 2^t) :
    valueAt i (totalPlanes t ts) = score i ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    simp [totalPlanes,value_addPlanes,value_weightedPlanes _ _ _ _ (hb x (.head _)),
      ih (fun y hy => hb y (.tail _ hy)),score]

/-- Boolean comparison of all scores with d in parallel. p marks the active vertices.
The set 'p' also bounds the high bits when the right-hand operand becomes zero. -/
def above (p : Nat) : List Nat → Nat → Nat
  | [], d => if d=0 then p else 0
  | a::xs, d =>
    let high := above p xs ((d+1)/2)
    if d%2=0 then high else high ||| (a &&& above p xs (d/2))

theorem above_correct (p i : Nat) (hp : p.testBit i = true) (xs : List Nat) (d : Nat) :
    (above p xs d).testBit i = true ↔ d ≤ valueAt i xs := by
  induction xs generalizing d with
  | nil =>
    by_cases h : d=0 <;> simp [above,valueAt,h,hp]
  | cons a xs ih =>
    by_cases hd : d%2=0
    · simp only [above,hd,if_true,ih,valueAt]
      cases a.testBit i <;> simp <;> omega
    · simp only [above,hd,if_false,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,valueAt]
      cases a.testBit i <;> simp <;> omega

theorem plane_cover {g : Nat → Nat} {p k d t : Nat} {ts : List CoverTerm} {planes : List Nat}
    (valid : ts.all (validTerm g) = true)
    (precision : ts.all (fun x => decide (x.weight < 2^t)) = true)
    (budget : cost ts < d * (k+1))
    (calculation : totalPlanes t ts = planes)
    (covered : p &&& above p planes d = p) : AtMost g p k := by
  intro C hp hi
  have hu := weighted_upper hp ts (fun x hx => validTerm_bucket (List.all_eq_true.mp valid x hx))
  have hl := weighted_lower hi ts d (by
    intro i hmem
    have hh := congrArg (fun n : Nat => n.testBit i) covered
    have bh : (above p planes d).testBit i = true := by simpa [Nat.testBit_and,hmem] using hh
    have v := (above_correct p i hmem planes d).mp bh
    rw [← calculation,value_totalPlanes] at v
    · exact v
    · intro x hx
      exact of_decide_eq_true (List.all_eq_true.mp precision x hx))
  apply Nat.le_of_not_gt
  intro hbig
  have hm : d*(k+1) ≤ d*C.length := Nat.mul_le_mul_left d hbig
  omega

end TernaryEdit35
