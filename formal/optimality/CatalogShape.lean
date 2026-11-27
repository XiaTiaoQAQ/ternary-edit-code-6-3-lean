import FastTwinNum
import ThirteenRegistry
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def recordWords (i : Nat) := localWords 13 (record13 i)
def cleanMember (mask v : Nat) : Bool :=
  decide (v<243) && (graph5At v &&& mask == (1<<<v))
def recordWellFormed (i : Nat) : Bool :=
  let mask := record13 i
  let xs := recordWords i
  (xs.length==13) && (asMask xs==mask) && (rank13 mask==i) && xs.all (cleanMember mask)

theorem localWords_nodup (f p : Nat) : (localWords f p).Nodup := by
  induction f generalizing p with
  | zero => simp [localWords]
  | succ f ih =>
    simp only [localWords]
    split
    · simp
    · split
      next on =>
        apply List.nodup_cons.mpr
        refine ⟨?_,ih _⟩
        intro mem
        have off := localWords_mem _ _ mem
        simp [without_testBit,Nat.one_shiftLeft,Nat.testBit_two_pow] at off
      next => simp

theorem same_members_of_length {a b : List Nat} (ha : a.Nodup)
    (sub : ∀ x∈a,x∈b) (len : a.length=b.length) : ∀ x∈b, x∈a := by
  induction a generalizing b with
  | nil =>
    have nul : b=[] := List.eq_nil_of_length_eq_zero len.symm
    subst b
    intro x mem
    exact mem
  | cons x tail ih =>
    have hx := sub x (List.Mem.head _)
    have nd := List.nodup_cons.mp ha
    have smaller : ∀ z∈tail,z∈b.erase x := by
      intro z hz
      have ne : z≠x := fun e => nd.1 (e ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.Mem.tail _ hz))
    have eq : tail.length=(b.erase x).length := by
      rw [List.length_erase_of_mem hx]
      simp only [List.length_cons] at len
      omega
    intro z hz
    by_cases same : z=x
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons.mpr (.inr (ih nd.2 smaller eq z ((List.mem_erase_of_ne same).mpr hz)))

#print axioms same_members_of_length
end TernaryEdit35.Fast
