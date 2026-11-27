import MatrixLookup

namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def swappedIndex (a b : Symbol) (i : Nat) := index ((wordAt 5 i).map (swapSym a b))

theorem swappedIndex_small (a b : Symbol) (i : Nat) : swappedIndex a b i < 243 := by
  simpa [swappedIndex] using index_lt ((wordAt 5 i).map (swapSym a b))

theorem swappedIndex_involutive (a b : Symbol) {i : Nat} (h : i<243) :
    swappedIndex a b (swappedIndex a b i)=i :=
  (by decide : ∀ s t : Symbol, ∀ j : Fin 243, swappedIndex s t (swappedIndex s t j.val)=j.val) a b ⟨i,h⟩

def fastRename (ops : List Exchange) (m : Nat) := transposeWith ops m &&& (2^243-1)

theorem fast_rename_eq (a b : Symbol) (ops : List Exchange)
    (route : ∀ i : Fin 243, readIndex ops i.val = some (swappedIndex a b i.val)) (m : Nat) :
    fastRename ops m=renameMask 5 a b m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fastRename,Nat.testBit_and,Nat.testBit_two_pow_sub_one,renameMask]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,asMask_bit]
  constructor
  · rintro ⟨on,lim⟩
    have hi : i<243 := of_decide_eq_true lim
    rw [transpose_index,route ⟨i,hi⟩] at on
    exact List.mem_map.mpr ⟨swappedIndex a b i,
      List.mem_filter.mpr ⟨List.mem_range.mpr (swappedIndex_small _ _ _),on⟩,swappedIndex_involutive a b hi⟩
  · intro inside
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp inside
    obtain ⟨range,on⟩ := List.mem_filter.mp hk
    change (transposeWith ops m).testBit (swappedIndex a b k)=true ∧ decide (swappedIndex a b k<243)=true
    have lim := swappedIndex_small a b k
    rw [transpose_index,route ⟨_,lim⟩]
    exact ⟨by simpa only [optionalBit,swappedIndex_involutive a b (List.mem_range.mp range)] using on,decide_eq_true lim⟩
end TernaryEdit35
