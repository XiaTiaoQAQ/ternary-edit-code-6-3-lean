import CrossData
import GridRegistry
import MaskIntersect
namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

def permittedBank (n : Nat) (occurs : Nat → Nat) (v : Nat) :=
  without ((1<<<n)-1) (joinedBits (((List.range 243).filter (cross01 v).testBit).map occurs))

theorem bank_preserves {n j m : Nat} {occurs : Nat → Nat} {leftMask rightMask : Nat}
    (hj : j<n) (inc : ∀ u, u<243 → (occurs u).testBit j=(rightMask.testBit u))
    {C : List Nat} (hc : Packing row6 C) (left : rowPins 0 leftMask C) (right : rowPins 1 rightMask C)
    (hm : leftMask.testBit m=true) : (permittedBank n occurs m).testBit j=true := by
  have all : ((1<<<n)-1).testBit j=true := by simp only [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  rw [permittedBank,without_testBit,all,Bool.true_and,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨t,ht,on⟩ := (joined_at _ _).mp bad
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨ur,edge⟩ := List.mem_filter.mp hu
  rw [inc u (List.mem_range.mp ur)] at on
  have absent := pins_free (a := 0) (b := 1) (by decide) hc left (right u on) m hm
  rw [cross01_eq,absent] at edge
  contradiction

theorem represented_suffix {n : Nat} (r : Registry)
    (complete : ∀ {T : List Word}, Admissible 5 T → T.length=n → Listed r.entries (codeBits T))
    {C : List Word} (hc : Admissible 6 C) (a : Symbol) (high : n≤headCount a C) :
    ∃ i, i<r.size ∧ rowPins a (r.entry i) (C.map index) := by
  let T := (tails a C).take n
  have ht : Admissible 5 T := (prefixSlice a hc).take n
  have le : n≤(tails a C).length := by rw [tails_length]; exact high
  have len : T.length=n := by simp [T,List.length_take,Nat.min_eq_left le]
  obtain ⟨m,listed,subset⟩ := complete ht len
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp listed
  refine ⟨i,List.mem_range.mp hi,?_⟩
  intro v hv
  have on := (sub_iff _ _).mp subset v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((asMask_bit _ _).mp on)
  exact List.mem_map.mpr ⟨a::w,prefixed_tail_mem (List.mem_of_mem_take hw),rfl⟩

theorem row_pin_range {C : List Word} (hc : Admissible 6 C) {a : Symbol} {m v : Nat}
    (pins : rowPins a m (C.map index)) (on : m.testBit v=true) : v<243 := by
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp (pins v on)
  have lt := index_lt w
  rw [hc.lengths w hw,eq] at lt
  change a.val+3*v<729 at lt
  omega
end TernaryEdit35
