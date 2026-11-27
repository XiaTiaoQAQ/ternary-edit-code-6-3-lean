import CatalogShape
import FastTwinSem
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem validated_record {i : Nat} (ok : recordWellFormed i=true) :
    (recordWords i).length=13 ∧ asMask (recordWords i)=record13 i ∧ rank13 (record13 i)=i ∧
    ∀ v∈recordWords i, v<243 ∧ graph5At v &&& record13 i=1<<<v := by
  simp only [recordWellFormed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,cleanMember,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem exactly_listed_by_coverage
    (cover : ∀ {C : List Word}, Admissible 5 C → C.length=13 → Listed reg13.entries (codeBits C))
    (well : OnRange (fun i => recordWellFormed i=true) 0 821520)
    {C : List Word} (hc : Admissible 5 C) (sz : C.length=13) :
    ∃ i : Fin 821520, record13 i.val=codeBits C ∧
      ∀ j : Fin 821520, record13 j.val=codeBits C → j=i := by
  obtain ⟨m,mem,subset⟩ := cover hc sz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have below : i<821520 := List.mem_range.mp hi
  obtain ⟨size,mask,rank,_⟩ := validated_record (well i (Nat.zero_le _) below)
  change record13 i &&& codeBits C=record13 i at subset
  have sub : ∀ x∈recordWords i, x∈C.map index := by
    intro x hx
    apply (asMask_bit _ _).mp
    apply (sub_iff _ _).mp subset
    rw [←mask]
    exact (asMask_bit _ _).mpr hx
  have llen : (recordWords i).length=(C.map index).length := by simp [size,sz]
  have reverse := same_members_of_length (localWords_nodup 13 (record13 i)) sub llen
  have eq : record13 i=codeBits C := by
    rw [←mask]
    apply Nat.eq_of_testBit_eq
    intro v
    change (asMask (recordWords i)).testBit v=(asMask (C.map index)).testBit v
    have iff : (asMask (recordWords i)).testBit v=true ↔ (asMask (C.map index)).testBit v=true := by
      rw [asMask_bit,asMask_bit]
      exact ⟨sub v,reverse v⟩
    cases a : (asMask (recordWords i)).testBit v <;> cases b : (asMask (C.map index)).testBit v <;>
      simp_all
  refine ⟨⟨i,below⟩,eq,?_⟩
  intro j ej
  apply Fin.ext
  have other := (validated_record (well j.val (Nat.zero_le _) j.isLt)).2.2.1
  rw [←eq] at ej
  rw [ej,rank] at other
  exact other.symm

theorem five_index_small {v : Nat} (h : v<243) : index (wordAt 5 v)=v :=
  (by decide : ∀ j : Fin 243,index (wordAt 5 j.val)=j.val) ⟨v,h⟩

theorem stored_code_sound (correct : ∀ i : Fin 243,graph5At i.val=conflicts 5 i.val)
    {i : Nat} (ok : recordWellFormed i=true) :
    let C := (recordWords i).map (wordAt 5)
    Admissible 5 C ∧ C.length=13 ∧ codeBits C=record13 i := by
  obtain ⟨sz,mask,_,clean⟩ := validated_record ok
  have nodup : (recordWords i).Nodup := localWords_nodup _ _
  constructor
  · constructor
    · intro w mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
      exact length_wordAt _ _
    · apply List.pairwise_map.mpr
      apply nodup.imp_of_mem
      intro a b ha hb ne z za zb
      have ac := clean a ha
      have bc := clean b hb
      have edge : (conflicts 5 a).testBit b=true := by
        apply (asMask_bit _ _).mpr
        exact List.mem_map.mpr ⟨wordAt 5 b,neighbors_iff.mpr ⟨length_wordAt _ _,z,za,zb⟩,five_index_small bc.1⟩
      have bit := congrArg (fun n : Nat => n.testBit b) ac.2
      have present : (record13 i).testBit b=true := mask ▸ (asMask_bit _ _).mpr hb
      rw [←correct ⟨a,ac.1⟩] at edge
      simp [Nat.testBit_and,edge,present,Nat.one_shiftLeft,Nat.testBit_two_pow,ne] at bit
  · constructor
    · simpa only [List.length_map] using sz
    · have eq : ((recordWords i).map (wordAt 5)).map index=recordWords i := by
        rw [List.map_map]
        calc
          List.map (index ∘ wordAt 5) (recordWords i) = List.map id (recordWords i) := by
            apply List.map_congr_left
            intro v hv
            exact five_index_small (clean v hv).1
          _ = recordWords i := List.map_id _
      simpa only [codeBits,eq] using mask

#print axioms exactly_listed_by_coverage
#print axioms stored_code_sound
end TernaryEdit35.Fast
