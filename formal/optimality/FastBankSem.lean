import FastBanks
import LocalFourGraph
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tier_eq {k : Nat} (hk : k<8) : tier k=makeTier k :=
  cache_hit _ _ _ hk _

theorem words_ok {k i v : Nat} (hk : k<8) (hi : i<(tier k).size) (h : v∈words k i) :
    ((tierRegistry k).entry i).testBit v=true := by
  simp only [words,allWords,cache_hit _ _ _ hk,wordsAt,cache_hit _ _ _ hi] at h
  exact localWords_mem _ _ h

theorem occurs_ok {k u i : Nat} (hk : k<8)
    (on : (occurrence k u).testBit i=true) : ((tierRegistry k).entry i).testBit u=true := by
  change ((marks[k]?.getD #[])[u]?.getD 0).testBit i=true at on
  have outer : marks[k]?.getD #[] = cache 81 (mark k) := cache_hit _ _ _ hk _
  rw [outer] at on
  simp only [cache,Array.getElem?_ofFn] at on
  by_cases hr : u<81
  · simp only [hr,if_pos,Option.getD_some] at on
    exact (List.mem_filter.mp ((asMask_bit _ _).mp on)).2
  · simp [hr] at on

theorem ban_eq {k : Nat} (hk : k<8) (c : Cell) {v : Nat} (hv : v<81) (d : Cell) :
    ban k c v d = deniedByWord row6 (fun _ => occurrence k) c v d := by
  simp only [ban,bans,cache_hit _ _ _ hk,makeBans,cache_hit _ _ _ c.isLt,
    cache_hit _ _ _ d.isLt,cache_hit _ _ _ hv,Nat.mod_eq_of_lt c.isLt,Nat.mod_eq_of_lt d.isLt]
  rw [show graph6At=row6 from funext graph6_eq]

theorem real_tier {C : List Nat} (hc : Packing row6 C) (bound : ∀ i∈C,i<729)
    {k : Nat} (hk : k<8) (c : Cell) (size : (middleList c C).length=k) :
    ∃ i, i<(tier k).size ∧ (tierRegistry k).entry i=asMask (middleList c C) := by
  have localPack := middle_packing hc bound c
  have sm {i : Nat} (hi : i∈middleList c C) := (word_of_middle bound hi).2
  have packing : Packing graph4At (middleList c C) := by
    refine ⟨localPack.nodup,?_⟩
    intro i hi j hj ne
    rw [graph4_eq,← cell_row4 c i (sm hi)]
    exact localPack.compatible i hi j hj ne
  have witness := patterns_complete graph4At 81 k (2^81-1) (middleList c C) packing
    (fun i hi => by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true (sm hi)) (fun _ hi => sm hi) size
  have mem : asMask (middleList c C) ∈ (tier k).toList := by
    rw [tier_eq hk,makeTier,Array.toList_toArray,List.mem_reverse]
    exact witness
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have lim : i<(tier k).size := by simpa using hi
  refine ⟨i,lim,?_⟩
  simpa only [tierRegistry,Array.getElem?_eq_getElem lim,Option.getD_some,Array.getElem_toList] using
    (show (tier k).toList[i]=asMask (middleList c C) from eq)

theorem verified_grid_profile (ks : Cell → Nat) (small : ∀ c,ks c<8) (root : Cell)
    (checked : OnRange (fun i => gridAt ks root i=true) 0 (tier (ks root)).size)
    {C : List Nat} (hc : Packing row6 C) (bound : ∀ i∈C,i<729)
    (counts : ∀ c,(middleList c C).length=ks c) : False := by
  let ids := fun c => real_tier hc bound (small c) c (counts c)
  let x := fun c => Classical.choose (ids c)
  have info (c : Cell) := Classical.choose_spec (ids c)
  let rs := fun c => tierRegistry (ks c)
  let inc := fun c => occurrence (ks c)
  let ws := fun c => words (ks c)
  let banned := fun (c : Cell) v (d : Cell) => ban (ks d) c v d
  have okI : IncidenceOK rs inc := fun d _ _ _ h => occurs_ok (small d) h
  have okW : wordMembersOK rs ws := fun c _ hi _ hv => words_ok (small c) hi hv
  have okD : ∀ c v d, v<81 → banned c v d = deniedByWord row6 inc c v d := by
    intro c v d hv
    exact ban_eq (small d) c hv d
  have comp0 := packed_composable hc bound rs inc okI ws okW banned okD x
    (fun c => (info c).1) (fun c v h => (asMask_bit _ _).mp (by simpa only [rs,x,(info c).2] using h))
  have comp : Composable (support ks) x := by
    intro c d ne
    have h := comp0 c d ne
    have eq : tierFull (ks d) = 2^(tier (ks d)).size-1 := cache_hit _ _ _ (small d) _
    simpa only [packedSupport,rs,ws,banned,support,eq,tierRegistry] using h
  have init : Live (starting ks root (x root)) x := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    have ne : root≠j := Ne.symm (by simpa using (List.mem_filter.mp hj).2)
    exact comp root j ne
  exact fastGrid_sound _ _ _ (checked (x root) (Nat.zero_le _) (info root).1) x comp init

#print axioms verified_grid_profile
end TernaryEdit35.Fast
