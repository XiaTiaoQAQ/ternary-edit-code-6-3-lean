import PrefixRegistryBound
namespace TernaryEdit35

def nextSym (x : Symbol) : Symbol := ⟨(x.val+1)%3,Nat.mod_lt _ (by decide)⟩
def prevSym (x : Symbol) : Symbol := ⟨(x.val+2)%3,Nat.mod_lt _ (by decide)⟩

theorem next_prev (x : Symbol) : nextSym (prevSym x)=x :=
  (by decide : ∀ x : Symbol, nextSym (prevSym x)=x) x

theorem prev_next (x : Symbol) : prevSym (nextSym x)=x :=
  (by decide : ∀ x : Symbol, prevSym (nextSym x)=x) x

theorem back_word {f g : Symbol → Symbol} (back : ∀ x, g (f x)=x) (w : Word) :
    (w.map f).map g=w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [back,ih]

theorem Compatible.relabel {u v : Word} (h : Compatible u v) (f g : Symbol → Symbol)
    (back : ∀ x, g (f x)=x) : Compatible (u.map f) (v.map f) := by
  intro z l r
  exact h (z.map g) (by simpa only [back_word back] using l.rename g)
    (by simpa only [back_word back] using r.rename g)

theorem Admissible.relabel {n : Nat} {C : List Word} (h : Admissible n C) (f g : Symbol → Symbol)
    (back : ∀ x,g (f x)=x) : Admissible n (C.map (List.map f)) := by
  constructor
  · rintro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    simpa only [List.length_map] using h.lengths v hv
  · exact List.pairwise_map.mpr (h.pairwise.imp (fun hc => hc.relabel f g back))

def rowEdge (A B : List Word) := ∀ u∈A, ∀ v∈B, Compatible (0::u) (1::v.map nextSym)

theorem double_next_word (w : Word) : (w.map nextSym).map nextSym=w.map prevSym := by
  have e : ∀ x : Symbol, nextSym (nextSym x)=prevSym x := by decide
  induction w with
  | nil => rfl
  | cons a t ih => simp [e,ih]

theorem balanced_implies_row_triangle {C : List Word} (hc : Admissible 6 C)
    (counts : ∀ a : Symbol, headCount a C=12) :
    ∃ A B D : List Word,
      Admissible 5 A ∧ A.length=12 ∧ Admissible 5 B ∧ B.length=12 ∧
      Admissible 5 D ∧ D.length=12 ∧ rowEdge A B ∧ rowEdge B D ∧ rowEdge D A := by
  let A := tails 0 C
  let B := (tails 1 C).map (List.map prevSym)
  let D := (tails 2 C).map (List.map nextSym)
  refine ⟨A,B,D,prefixSlice 0 hc,?_,(prefixSlice 1 hc).relabel prevSym nextSym next_prev,?_,
    (prefixSlice 2 hc).relabel nextSym prevSym prev_next,?_,?_,?_,?_⟩
  · simp [A,tails_length,counts]
  · simp [B,tails_length,counts]
  · simp [D,tails_length,counts]
  · intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    rw [back_word next_prev]
    exact hc.mem_compatible (prefixed_tail_mem ha) (prefixed_tail_mem ht) (by simp)
  · intro b hb d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    have co := hc.mem_compatible (prefixed_tail_mem hs) (prefixed_tail_mem ht) (by simp)
    rw [double_next_word]
    exact co.relabel prevSym nextSym next_prev
  · intro d hd a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    have co := hc.mem_compatible (prefixed_tail_mem ht) (prefixed_tail_mem ha) (by simp)
    exact co.relabel nextSym prevSym prev_next

#print axioms balanced_implies_row_triangle
end TernaryEdit35
