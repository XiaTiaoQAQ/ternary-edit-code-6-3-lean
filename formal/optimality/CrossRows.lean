import Graph5Valid
import Graph6Valid
import PrefixRegistryBound
import GreedyColor

namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def interRow (a b : Symbol) (v : Nat) : Nat :=
  asMask ((List.range 243).filter (fun j => (row6 (a.val+3*v)).testBit (b.val+3*j)))

def rowPins (a : Symbol) (m : Nat) (C : List Nat) : Prop :=
  ∀ v, m.testBit v=true → a.val+3*v∈C

def removeRows (pick bans : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,_,p => p
  | n+1,m,p =>
    if m=0 then p else
    let v := pick m
    if m.testBit v then removeRows pick bans n (without m (1<<<v)) (without p (bans v)) else p

theorem removed_live {pick bans : Nat → Nat} (f : Nat) {m p j : Nat} (on : p.testBit j=true)
    (free : ∀ v, m.testBit v=true → (bans v).testBit j=false) :
    (removeRows pick bans f m p).testBit j=true := by
  induction f generalizing m p with
  | zero => exact on
  | succ f ih =>
    simp only [removeRows]
    split
    · exact on
    · split
      next bit =>
        apply ih
        · simp [without_testBit,on,free _ bit]
        · intro q h
          simp only [without_testBit,Bool.and_eq_true] at h
          exact free q h.1
      next => exact on

theorem pins_free {a b : Symbol} (ne : a≠b) {m j : Nat} {C : List Nat} (hp : Packing row6 C)
    (pins : rowPins a m C) (hb : b.val+3*j∈C) :
    ∀ v, m.testBit v=true → (interRow a b v).testBit j=false := by
  intro v hv
  apply Bool.eq_false_iff.mpr
  intro hit
  have h := (List.mem_filter.mp ((asMask_bit _ _).mp hit)).2
  have diff : a.val+3*v ≠ b.val+3*j := by
    have na : a.val≠b.val := fun eq => ne (Fin.ext eq)
    have := a.isLt
    have := b.isLt
    omega
  rw [hp.compatible _ (pins v hv) _ hb diff] at h
  contradiction

def thirdPool (p0 p1 : Nat → Nat) (a b : Nat) :=
  removeRows pick5 p1 13 b (removeRows pick5 p0 13 a (fullMask 5))

theorem third_bound {p0 p1 : Nat → Nat}
    (ok0 : ∀ v, p0 v=interRow 0 2 v) (ok1 : ∀ v, p1 v=interRow 1 2 v)
    {a b k : Nat} (bounded : AtMost row5 (thirdPool p0 p1 a b) k)
    {C : List Word} (hc : Admissible 6 C)
    (ha : rowPins 0 a (C.map index)) (hb : rowPins 1 b (C.map index)) : headCount 2 C≤k := by
  have hp := (smaller_graph_packing graph6_valid hc).1
  have tail := prefixSlice 2 hc
  obtain ⟨hpt,hin⟩ := smaller_graph_packing graph5_valid tail
  rw [← tails_length,←List.length_map (f := index)]
  apply bounded _ hpt
  intro j hj
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
  have jIn : (2 : Symbol).val+3*index w∈C.map index :=
    List.mem_map.mpr ⟨2::w,prefixed_tail_mem hw,rfl⟩
  apply removed_live
  · apply removed_live
    · exact hin _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
    · intro v hv
      rw [ok0]
      exact pins_free (a := 0) (b := 2) (by decide) hp ha jIn v hv
  · intro v hv
    rw [ok1]
    exact pins_free (a := 1) (b := 2) (by decide) hp hb jIn v hv
end TernaryEdit35
