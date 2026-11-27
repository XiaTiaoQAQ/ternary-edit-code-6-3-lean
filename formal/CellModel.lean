import PatternSearch
import PatternCatalog

namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def cellOf (i : Nat) : Cell := ⟨3*(i%3)+(i/243)%3, by omega⟩
def middleOf (i : Nat) := (i/3)%81
def cellWord (c : Cell) (m : Nat) := c.val/3 + 3*m + 243*(c.val%3)

theorem cellWord_back (i : Nat) (h : i < 729) :
    cellWord (cellOf i) (middleOf i) = i :=
  (by decide : ∀ j : Fin 729, cellWord (cellOf j.val) (middleOf j.val) = j.val) ⟨i,h⟩

theorem cellWord_decode (c : Cell) (i : Fin 81) :
    cellOf (cellWord c i.val)=c ∧ middleOf (cellWord c i.val)=i.val :=
  (by decide : ∀ d : Cell, ∀ j : Fin 81,
     cellOf (cellWord d j.val)=d ∧ middleOf (cellWord d j.val)=j.val) c i

theorem cellWord_inj {c d : Cell} {i j : Nat} (hi : i < 81) (hj : j < 81)
    (e : cellWord c i = cellWord d j) : c=d ∧ i=j := by
  have a := cellWord_decode c ⟨i,hi⟩
  have b := cellWord_decode d ⟨j,hj⟩
  exact ⟨a.1.symm.trans ((congrArg cellOf e).trans b.1),a.2.symm.trans ((congrArg middleOf e).trans b.2)⟩

def middleList (c : Cell) (C : List Nat) : List Nat :=
  (C.filter (fun x => cellOf x == c)).map middleOf

theorem word_of_middle {c : Cell} {C : List Nat} (bound : ∀ i ∈ C, i<729)
    {m : Nat} (hm : m ∈ middleList c C) : cellWord c m ∈ C ∧ m<81 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  obtain ⟨mem,eq⟩ := List.mem_filter.mp hi
  have he : cellOf i=c := beq_iff_eq.mp eq
  rw [← he,cellWord_back i (bound i mem)]
  exact ⟨mem,Nat.mod_lt _ (by decide)⟩

def cellGraph (g : Nat → Nat) (c : Cell) (m : Nat) := asMask ((List.range 81).filter
    (fun j => (g (cellWord c m)).testBit (cellWord c j)))

theorem middle_packing {g : Nat → Nat} {C : List Nat} (hc : Packing g C)
    (bound : ∀ i ∈ C, i<729) (c : Cell) : Packing (cellGraph g c) (middleList c C) := by
  constructor
  · apply List.pairwise_map.mpr
    have nodup := (hc.filter (fun x => cellOf x == c)).nodup
    apply nodup.imp_of_mem
    intro a b ha hb ne eq
    have ⟨ma,ea⟩ := List.mem_filter.mp ha
    have ⟨mb,eb⟩ := List.mem_filter.mp hb
    have ac := (cellWord_back a (bound a ma)).symm
    have bc := cellWord_back b (bound b mb)
    rw [beq_iff_eq.mp ea] at ac
    rw [beq_iff_eq.mp eb] at bc
    exact ne (ac.trans ((congrArg (cellWord c) eq).trans bc))
  · intro a ha b hb ne
    obtain ⟨aa,ab⟩ := word_of_middle bound ha
    obtain ⟨ba,bb⟩ := word_of_middle bound hb
    have hn : cellWord c a ≠ cellWord c b := fun e => ne (cellWord_inj ab bb e).2
    apply Bool.eq_false_iff.mpr
    intro bad
    have hit := (List.mem_filter.mp ((asMask_bit _ _).mp bad)).2
    rw [hc.compatible _ aa _ ba hn] at hit
    contradiction

def cellPatterns (g : Nat → Nat) (c : Cell) (k : Nat) : List Nat :=
  patterns (cellGraph g c) 81 k (2^81-1)

theorem real_pattern {g : Nat → Nat} {C : List Nat} (hc : Packing g C)
    (bound : ∀ i ∈ C, i<729) (c : Cell) :
    asMask (middleList c C) ∈ cellPatterns g c (middleList c C).length := by
  apply patterns_complete _ _ _ _ _ (middle_packing hc bound c)
  · intro i hi; simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact (word_of_middle bound hi).2
  · intro i hi; exact (word_of_middle bound hi).2
  · rfl

/-- Convert an integer mask into the positions below 81 that it contains. -/
def memberWords (mask : Nat) := (List.range 81).filter mask.testBit

def avoidWord (g : Nat → Nat) (c : Cell) (v : Nat) (d : Cell) (dest : List Nat) : Nat :=
  asMask ((List.range dest.length).filter (fun j =>
    (memberWords (dest[j]!)).all (fun m => !(g (cellWord c v)).testBit (cellWord d m))))

def allowedPatterns (g : Nat → Nat) (catalogs : Cell → List Nat) : Support :=
  fun c i d => (memberWords ((catalogs c)[i]!)).foldl
    (fun a v => a &&& avoidWord g c v d (catalogs d)) (2^(catalogs d).length-1)

theorem fold_intersection_bit (xs : List Nat) (f : Nat → Nat) (p j : Nat)
    (hp : p.testBit j = true) (hs : ∀ x ∈ xs, (f x).testBit j = true) :
    (xs.foldl (fun a v => a &&& f v) p).testBit j = true := by
  induction xs generalizing p with
  | nil => exact hp
  | cons x xs ih =>
    exact ih _ (by simp [Nat.testBit_and,hp,hs x (.head _)]) (fun _ hx => hs _ (.tail _ hx))

theorem compose_middle_patterns {g : Nat → Nat} {C : List Nat} (hc : Packing g C)
    (bound : ∀ i ∈ C, i<729) (catalogs : Cell → List Nat) (choose : Cell → Nat)
    (valid : ∀ c, choose c < (catalogs c).length)
    (word : ∀ c, (catalogs c)[choose c]! = asMask (middleList c C)) :
    Composable (allowedPatterns g catalogs) choose := by
  intro c d ne
  apply fold_intersection_bit
  · simpa using valid d
  · intro v hv
    apply (asMask_bit _ _).mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (valid d),List.all_eq_true.mpr ?_⟩
    intro m hm
    have first := (List.mem_filter.mp hv).2
    have last := (List.mem_filter.mp hm).2
    rw [word c] at first
    rw [word d] at last
    obtain ⟨a,ha⟩ := word_of_middle bound ((asMask_bit _ _).mp first)
    obtain ⟨b,hb⟩ := word_of_middle bound ((asMask_bit _ _).mp last)
    have hn : cellWord c v ≠ cellWord d m := fun e => ne (cellWord_inj ha hb e).1
    simp [hc.compatible _ a _ b hn]

def cellIds : List Cell := [0,1,2,3,4,5,6,7,8]

def wholeDomains (catalogs : Cell → List Nat) : List Domain :=
  cellIds.map (fun c => ⟨c,2^(catalogs c).length-1⟩)

theorem grid_excludes_profile {g : Nat → Nat} (counts : Cell → Nat)
    (order : List Domain → List Domain) (perm : ∀ ds, (order ds).Perm ds)
    (capacity fuel : Nat)
    (ok : let cats := fun c => cellPatterns g c (counts c)
          grid (allowedPatterns g cats) chooseLowest order capacity fuel (wholeDomains cats) = true)
    (C : List Nat) (hc : Packing g C) (bound : ∀ i ∈ C, i<729)
    (sizes : ∀ c, (middleList c C).length = counts c) : False := by
  let cats := fun c => cellPatterns g c (counts c)
  have inside (c : Cell) : asMask (middleList c C) ∈ cats c := by
    simpa [cats,← sizes c] using real_pattern hc bound c
  have existsId (c : Cell) : ∃ i, i < (cats c).length ∧
      (cats c)[i]! = asMask (middleList c C) := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (inside c)
    exact ⟨i,hi,by rw [getElem!_pos]; exact eq⟩
  let choose := fun c => Classical.choose (existsId c)
  have val (c : Cell) := Classical.choose_spec (existsId c)
  apply grid_sound _ chooseLowest order perm capacity fuel (wholeDomains cats) ok choose
  · exact compose_middle_patterns hc bound cats choose (fun c => (val c).1) (fun c => (val c).2)
  · intro d hd
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
    simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using (val c).1

end TernaryEdit35
