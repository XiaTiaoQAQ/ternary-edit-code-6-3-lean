import CellModel
import Registry

namespace TernaryEdit35

/-- Only positive incidence entries must really occur in the selected pattern. -/
def IncidenceOK (rs : Cell → Registry) (inc : Cell → Nat → Nat) :=
  ∀ d u i, i<(rs d).size → (inc d u).testBit i=true → ((rs d).entry i).testBit u=true

def joinedBits (xs : List Nat) := xs.foldl (· ||| ·) 0

theorem joined_at (xs : List Nat) (j : Nat) : (joinedBits xs).testBit j=true ↔
    ∃ x ∈ xs,x.testBit j=true := by
  have aux (t : List Nat) (p : Nat) : (t.foldl (· ||| ·) p).testBit j =
      (p.testBit j || t.any (fun x => x.testBit j)) := by
    induction t generalizing p with
    | nil => simp
    | cons x t ih => simp [ih,Nat.testBit_or,Bool.or_assoc]
  simp [joinedBits,aux,List.any_eq_true]

/-- For a selected word, look up all patterns in the other cell containing a conflicting word. -/
def deniedByWord (g : Nat → Nat) (inc : Cell → Nat → Nat) (c : Cell) (v : Nat) (d : Cell) :=
  joinedBits (((List.range 81).filter (fun u =>
      (g (cellWord c v)).testBit (cellWord d u))).map (inc d))

def wordMembersOK (rs : Cell → Registry) (words : Cell → Nat → List Nat) :=
  ∀ c i, i<(rs c).size → ∀ v ∈ words c i, ((rs c).entry i).testBit v=true

def packedSupport (rs : Cell → Registry) (words : Cell → Nat → List Nat)
    (denied : Cell → Nat → Cell → Nat) : Support := fun c i d =>
  without (2^(rs d).size-1) (joinedBits ((words c i).map (fun v => denied c v d)))

theorem packed_composable {g : Nat → Nat} {C : List Nat} (pack : Packing g C)
    (bound : ∀ i ∈ C,i<729) (rs : Cell → Registry) (inc : Cell → Nat → Nat)
    (iv : IncidenceOK rs inc) (words : Cell → Nat → List Nat) (wv : wordMembersOK rs words)
    (denied : Cell → Nat → Cell → Nat)
    (df : ∀ c v d, v<81 → denied c v d = deniedByWord g inc c v d)
    (pick : Cell → Nat) (ids : ∀ c,pick c < (rs c).size)
    (present : ∀ c v,((rs c).entry (pick c)).testBit v=true → v∈middleList c C) :
    Composable (packedSupport rs words denied) pick := by
  intro c d ne
  simp only [packedSupport,without_testBit,Nat.testBit_two_pow_sub_one,decide_eq_true (ids d),Bool.true_and,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨z,hz,bit⟩ := (joined_at _ _).mp bad
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  have p := present c v (wv c _ (ids c) v hv)
  obtain ⟨left,vl⟩ := word_of_middle bound p
  rw [df c v d vl] at bit
  obtain ⟨q,hq,qbit⟩ := (joined_at _ _).mp bit
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
  have actual := present d u (iv d u _ (ids d) qbit)
  obtain ⟨right,ur⟩ := word_of_middle bound actual
  have diff : cellWord c v ≠ cellWord d u := fun he => ne (cellWord_inj vl ur he).1
  have fail := (List.mem_filter.mp hu).2
  rw [pack.compatible _ left _ right diff] at fail
  contradiction

def registryDomains (rs : Cell → Registry) : List Domain :=
  cellIds.map (fun c => ⟨c,2^(rs c).size-1⟩)

theorem grid_registry_excludes {g : Nat → Nat} {C : List Nat} (hc : Packing g C)
    (bound : ∀ i ∈ C, i<729) (rs : Cell → Registry)
    (coverage : ∀ c, Listed (rs c).entries (asMask (middleList c C)))
    (inc : Cell → Nat → Nat) (iv : IncidenceOK rs inc)
    (words : Cell → Nat → List Nat) (wv : wordMembersOK rs words)
    (denied : Cell → Nat → Cell → Nat)
    (df : ∀ c v d, v<81 → denied c v d = deniedByWord g inc c v d)
    (order : List Domain → List Domain) (perm : ∀ ds,(order ds).Perm ds)
    (cap fuel : Nat) (ok : grid (packedSupport rs words denied) chooseLowest order cap fuel (registryDomains rs)=true) : False := by
  have chooseId (c : Cell) : ∃ i,i<(rs c).size ∧ ∀ v,((rs c).entry i).testBit v=true → v∈middleList c C := by
    obtain ⟨m,hm,sub⟩ := coverage c
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨i,List.mem_range.mp hi,fun v h => (asMask_bit _ _).mp ((sub_iff _ _).mp sub v h)⟩
  let choose := fun c => Classical.choose (chooseId c)
  have good (c : Cell) := Classical.choose_spec (chooseId c)
  apply grid_sound _ chooseLowest order perm cap fuel _ ok choose
  · exact packed_composable hc bound rs inc iv words wv denied df choose (fun c => (good c).1) (fun c => (good c).2)
  · intro d hd
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
    simpa using (good c).1

end TernaryEdit35
