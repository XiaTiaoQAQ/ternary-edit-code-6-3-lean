import PackedWeights

namespace TernaryEdit35

def population (f : Nat → Nat) (C : List Nat) := (C.map f).sum

def PackedLimit (g : Nat → Nat) (base width value limit : Nat) : Prop :=
  ∃ f : Nat → Nat, numeral base f 0 width = value ∧
    (∀ i, f i ≤ limit) ∧ ∀ C, Packing g C → population f C ≤ limit

theorem population_add (f h : Nat → Nat) (C : List Nat) :
    population (fun i => f i+h i) C = population f C + population h C := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    change f a+h a+population _ C = (f a+population _ C)+(h a+population _ C)
    rw [ih]; omega

theorem population_scale (f : Nat → Nat) (w : Nat) (C : List Nat) :
    population (fun i => w*f i) C = w*population f C := by
  induction C with
  | nil => simp [population]
  | cons a C ih =>
    change w*f a+population _ C = w*(f a+population _ C)
    rw [ih,Nat.mul_add]

theorem packed_zero (g : Nat → Nat) (base width : Nat) : PackedLimit g base width 0 0 := by
  refine ⟨fun _ => 0,numeral_zero _ _ _,fun _ => Nat.le_refl _,?_⟩
  intro C _
  have q (D : List Nat) : (D.map (fun _ => (0 : Nat))).sum = 0 := by
    induction D with
    | nil => rfl
    | cons a D ih => simpa using ih
  simp [population,q C]

theorem packed_add {g base width a b l k} (h₁ : PackedLimit g base width a l)
    (h₂ : PackedLimit g base width b k) : PackedLimit g base width (a+b) (l+k) := by
  obtain ⟨f,ef,lf,cf⟩ := h₁
  obtain ⟨h,eh,lh,ch⟩ := h₂
  refine ⟨fun i => f i+h i,by rw [numeral_add,ef,eh],fun i => Nat.add_le_add (lf i) (lh i),?_⟩
  intro C hc
  rw [population_add]
  exact Nat.add_le_add (cf C hc) (ch C hc)

theorem packed_scale {g base width a k} (w : Nat) (h₁ : PackedLimit g base width a k) :
    PackedLimit g base width (w*a) (w*k) := by
  obtain ⟨f,ef,lf,cf⟩ := h₁
  refine ⟨fun i => w*f i,by rw [numeral_scale,ef],fun i => Nat.mul_le_mul_left w (lf i),?_⟩
  intro C hc
  rw [population_scale]
  exact Nat.mul_le_mul_left w (cf C hc)

theorem packed_bucket {g : Nat → Nat} {base width b value : Nat} {xs : List Nat}
    (hv : Bucket g b) (hm : asMask xs=b) (nd : xs.Nodup)
    (within : xs.all (fun x => decide (x<width)) = true) (val : sparseNumeral base xs = value) :
    PackedLimit g base width value 1 := by
  let f := fun i => if i∈xs then 1 else 0
  have enc := sparse_numeral base width nd (fun i hi => of_decide_eq_true (List.all_eq_true.mp within i hi))
  refine ⟨f,enc.symm.trans val,fun i => by unfold f; split <;> decide,?_⟩
  intro C hp
  have sum : population f C = countIn b C := by
    clear hp
    induction C with
    | nil => rfl
    | cons a C ih =>
      have eq : b.testBit a = true ↔ a∈xs := by rw [←hm,asMask_bit]
      change f a+population f C = _
      rw [ih]
      cases hbit : b.testBit a <;> simp_all [countIn,List.filter_cons,f] <;> omega
  rw [sum]
  exact bucket_bound hv _ (hp.filter (fun i => b.testBit i)) (fun _ h => (List.mem_filter.mp h).2)

def charge (db : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i,w)::rest => w*db i + charge db rest

def totalCost : List (Nat × Nat) → Nat
  | [] => 0
  | (_,w)::rest => w+totalCost rest

theorem integral_dual {g base width} (db : Nat → Nat) (ok : ∀ i, PackedLimit g base width (db i) 1)
    (terms : List (Nat × Nat)) : PackedLimit g base width (charge db terms) (totalCost terms) := by
  induction terms with
  | nil => exact packed_zero _ _ _
  | cons t ts ih =>
    obtain ⟨i,w⟩ := t
    simpa [charge,totalCost] using packed_add (packed_scale w (ok i)) ih

def sufficientDigits (base width value p d : Nat) : Bool :=
  (List.range width).all (fun i => !p.testBit i || decide (d ≤ value/base^i%base))

theorem packed_bound {g : Nat → Nat} {base width value limit d p k : Nat}
    (lim : PackedLimit g base width value limit) (prec : limit<base)
    (cap : limit<d*(k+1)) (sz : p<2^width) (hit : sufficientDigits base width value p d = true) :
    AtMost g p k := by
  obtain ⟨f,enc,per,within⟩ := lim
  intro C hp hi
  have good (i : Nat) (on : p.testBit i = true) : d≤f i := by
    have idx : i<width := by
      apply Nat.lt_of_not_ge; intro neg
      have bigger : 2^width≤2^i := Nat.pow_le_pow_right (by decide) neg
      have hh := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sz bigger)
      simp [on] at hh
    have dig := read_numeral base (by omega) f 0 width i (fun j => Nat.lt_of_le_of_lt (per j) prec) idx
    have hh := List.all_eq_true.mp hit i (List.mem_range.mpr idx)
    simp only [on,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hh
    simpa [←enc,dig] using hh
  have low : d*C.length ≤ population f C := by
    clear hp
    induction C with
    | nil => simp [population]
    | cons a C ih =>
      have ha := good a (hi a (.head _))
      have ht := ih (fun i hh => hi i (.tail _ hh))
      change d*(C.length+1) ≤ f a+population f C
      rw [Nat.mul_succ]; omega
  have upper := within C hp
  apply Nat.le_of_not_gt
  intro big
  have reverse : d*(k+1) ≤ d*C.length := Nat.mul_le_mul_left d big
  omega

end TernaryEdit35
