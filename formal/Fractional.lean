import Quota

namespace TernaryEdit35

/-- One term of a fractional clique cover, after all weights have been
multiplied by a common positive denominator. -/
structure CoverTerm where
  mask : Nat
  weight : Nat
  members : List Nat

def validTerm (g : Nat → Nat) (t : CoverTerm) : Bool :=
  (asMask t.members == t.mask) && t.members.all
    (fun i => t.mask &&& ((1 <<< i) ||| g i) == t.mask)

theorem validTerm_bucket {g : Nat → Nat} {t : CoverTerm} (h : validTerm g t = true) :
    Bucket g t.mask := by
  simp only [validTerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro i j hi hj hne
  have hm := (asMask_bit t.members i).mp (h.1 ▸ hi)
  have row := congrArg (fun x : Nat => x.testBit j) (h.2 i hm)
  simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hne, hj] using row

def cost : List CoverTerm → Nat
  | [] => 0
  | t::ts => t.weight + cost ts

def score (i : Nat) : List CoverTerm → Nat
  | [] => 0
  | t::ts => (if t.mask.testBit i then t.weight else 0) + score i ts

def sumScores (C : List Nat) (ts : List CoverTerm) : Nat :=
  (C.map (fun i => score i ts)).sum

theorem sumScores_cons (C : List Nat) (t : CoverTerm) (ts : List CoverTerm) :
    sumScores C (t::ts) = t.weight * countIn t.mask C + sumScores C ts := by
  induction C with
  | nil => simp [sumScores,countIn]
  | cons i C ih =>
    change score i (t::ts) + sumScores C (t::ts) = _ + (score i ts + sumScores C ts)
    rw [ih]
    cases hh : t.mask.testBit i <;>
      simp [score,countIn,List.filter_cons,hh,Nat.mul_succ] <;> omega

theorem weighted_upper {g : Nat → Nat} {C : List Nat} (hp : Packing g C)
    (ts : List CoverTerm) (hv : ∀ t ∈ ts, Bucket g t.mask) : sumScores C ts ≤ cost ts := by
  induction ts with
  | nil =>
    induction C with
    | nil => decide
    | cons a C ih =>
      have htail : Packing g C :=
        ⟨(List.pairwise_cons.mp hp.nodup).2, fun a ha b hb ne =>
          hp.compatible a (.tail _ ha) b (.tail _ hb) ne⟩
      simpa [sumScores,score,cost] using ih htail
  | cons t ts ih =>
    have tail := ih (fun b hb => hv b (.tail _ hb))
    have one := bucket_bound (hv t (.head _)) _ (hp.filter (fun i => t.mask.testBit i))
      (fun _ hx => (List.mem_filter.mp hx).2)
    have mul := Nat.mul_le_mul_left t.weight one
    change t.weight * countIn t.mask C ≤ t.weight * 1 at mul
    rw [sumScores_cons,cost]
    simp only [Nat.mul_one] at mul
    omega

theorem weighted_lower {p : Nat} {C : List Nat} (hi : Inside p C) (ts : List CoverTerm) (d : Nat)
    (hh : ∀ i, p.testBit i = true → d ≤ score i ts) : d * C.length ≤ sumScores C ts := by
  induction C with
  | nil => simp [sumScores]
  | cons a C ih =>
    have ha := hh a (hi a (.head _))
    have ht := ih (fun i hi' => hi i (.tail _ hi'))
    change d * (C.length+1) ≤ score a ts + sumScores C ts
    rw [Nat.mul_succ]
    omega

def dualOK (g : Nat → Nat) (width p k d : Nat) (ts : List CoverTerm) : Bool :=
  decide (p < 2^width) && ts.all (validTerm g) &&
  decide (cost ts < d*(k+1)) &&
  (List.range width).all (fun i => !p.testBit i || decide (d ≤ score i ts))

theorem fractional_bound {g : Nat → Nat} {width p k d : Nat} {ts : List CoverTerm}
    (h : dualOK g width p k d ts = true) : AtMost g p k := by
  simp only [dualOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hw,hv⟩,hc⟩,ha⟩ := h
  intro C hp hi
  have hupper := weighted_upper hp ts (fun t ht => validTerm_bucket (hv t ht))
  have hlower := weighted_lower hi ts d (by
    intro i hb
    have ilt : i < width := by
      apply Nat.lt_of_not_ge
      intro hge
      have bound : 2^width ≤ 2^i := Nat.pow_le_pow_right (by decide) hge
      have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw bound)
      simp [hb] at hf
    simpa [hb] using ha i (List.mem_range.mpr ilt))
  apply Nat.le_of_not_gt
  intro hbig
  have hm : d*(k+1) ≤ d*C.length := Nat.mul_le_mul_left d hbig
  omega

end TernaryEdit35
