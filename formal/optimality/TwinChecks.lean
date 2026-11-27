import CrossData
import TwinSearch
namespace TernaryEdit35
set_option maxHeartbeats 0

def twinCheck (graph x01 x02 x12 pick : Nat → Nat) (seed k cap : Nat) :=
  excludeTwin graph x12 pick cap k (removeRows pick x01 13 seed (fullMask 5))
    (removeRows pick x02 13 seed (fullMask 5))

theorem actual_tail {C : List Word} (a : Symbol) {i : Nat} (hi : i∈(tails a C).map index) :
    a.val+3*i∈C.map index := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
  exact List.mem_map.mpr ⟨_,prefixed_tail_mem hw,rfl⟩

theorem checking_twin {graph x01 x02 x12 pick : Nat → Nat}
    (same : ∀ v, graph v=row5 v)
    (eq01 : ∀ v, x01 v=interRow 0 1 v) (eq02 : ∀ v, x02 v=interRow 0 2 v)
    (eq12 : ∀ v, x12 v=interRow 1 2 v)
    {seed k cap : Nat} (checked : twinCheck graph x01 x02 x12 pick seed k cap=true)
    {C : List Word} (hc : Admissible 6 C) (pins : rowPins 0 seed (C.map index))
    (h1 : k≤headCount 1 C) : headCount 2 C≤cap := by
  have hp := (smaller_graph_packing graph6_valid hc).1
  let B := (tails 1 C).map index
  let D := (tails 2 C).map index
  have t1 := smaller_graph_packing graph5_valid (prefixSlice 1 hc)
  have t2 := smaller_graph_packing graph5_valid (prefixSlice 2 hc)
  have eq : graph=row5 := funext same
  subst graph
  have apart : RowsApart x12 B D := by
    intro i hi j hj
    rw [eq12]
    apply Bool.eq_false_iff.mpr
    intro bad
    have on := (List.mem_filter.mp ((asMask_bit _ _).mp bad)).2
    have conflict := hp.compatible _ (actual_tail 1 hi) _ (actual_tail 2 hj) (by change 1+3*i≠2+3*j;omega)
    exact Bool.noConfusion (conflict.symm.trans on)
  have live {d : Symbol} (nd : (0 : Symbol)≠d) {x : Nat → Nat} (eqx : ∀ v,x v=interRow 0 d v)
      (ins : Inside (fullMask 5) ((tails d C).map index)) :
      Inside (removeRows pick x 13 seed (fullMask 5)) ((tails d C).map index) := by
    intro i hi
    apply removed_live 13 (ins i hi)
    intro v hv
    rw [eqx]
    exact pins_free nd hp pins (actual_tail d hi) v hv
  have n : k≤B.length := by simpa [B,tails_length] using h1
  have atmost := excludeTwin_sound cap k _ _ checked t1.1 t2.1 (live (by decide) eq01 t1.2)
    (live (by decide) eq02 t2.2) apart n
  change D.length≤cap at atmost
  simpa only [D,List.length_map,tails_length] using atmost
end TernaryEdit35
