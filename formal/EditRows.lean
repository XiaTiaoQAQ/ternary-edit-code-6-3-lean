import PackingGraph

namespace TernaryEdit35

def replacements : Word → List Word
  | [] => [[]]
  | a :: t => alphabet.map (fun b => b :: t) ++ (replacements t).map (fun u => a :: u)

def deletions : Word → List Word
  | [] => []
  | a :: t => t :: (deletions t).map (fun u => a :: u)

def insertions : Word → List Word
  | [] => alphabet.map (fun a => [a])
  | a :: t => alphabet.map (fun b => b :: a :: t) ++ (insertions t).map (fun u => a :: u)

theorem replacements_sound {v w : Word} (h : v ∈ replacements w) : OneEdit w v := by
  induction w generalizing v with
  | nil => simp [replacements] at h; subst v; exact .unchanged _
  | cons a t ih =>
    simp only [replacements, List.mem_append, List.mem_map] at h
    rcases h with ⟨b,_,rfl⟩ | ⟨u,hu,rfl⟩
    · exact .replace _ _ _
    · exact .keep a (ih hu)

theorem deletions_sound {v w : Word} (h : v ∈ deletions w) : OneEdit w v := by
  induction w generalizing v with
  | nil => simp [deletions] at h
  | cons a t ih =>
    simp only [deletions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u,hu,rfl⟩
    · exact .delete _ _
    · exact .keep a (ih hu)

theorem insertions_sound {v w : Word} (h : v ∈ insertions w) : OneEdit w v := by
  induction w generalizing v with
  | nil =>
    simp only [insertions, List.mem_map] at h
    obtain ⟨a,_,rfl⟩ := h
    exact .insert _ _
  | cons a t ih =>
    simp only [insertions, List.mem_append, List.mem_map] at h
    rcases h with ⟨b,_,rfl⟩ | ⟨u,hu,rfl⟩
    · exact .insert _ _
    · exact .keep a (ih hu)

@[simp] theorem length_replacement {w v : Word} (h : v ∈ replacements w) : v.length = w.length := by
  induction w generalizing v with
  | nil => simpa [replacements] using h
  | cons a t ih =>
    simp only [replacements, List.mem_append, List.mem_map] at h
    rcases h with ⟨b,_,rfl⟩ | ⟨u,hu,rfl⟩
    · rfl
    · simp [ih hu]

theorem length_deletion {w v : Word} (h : v ∈ deletions w) : v.length + 1 = w.length := by
  induction w generalizing v with
  | nil => simp [deletions] at h
  | cons a t ih =>
    simp only [deletions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u,hu,rfl⟩
    · rfl
    · simp [ih hu]

theorem length_insertion {w v : Word} (h : v ∈ insertions w) : v.length = w.length + 1 := by
  induction w generalizing v with
  | nil => simp [insertions] at h; obtain ⟨_,_,rfl⟩ := h; rfl
  | cons a t ih =>
    simp only [insertions, List.mem_append, List.mem_map] at h
    rcases h with ⟨b,_,rfl⟩ | ⟨u,hu,rfl⟩
    · rfl
    · simp [ih hu]

def nearRows (w : Word) : List Word :=
  (replacements w).flatMap replacements ++ (deletions w).flatMap insertions

theorem nearRows_sound {u v : Word} (h : v ∈ nearRows u) :
    v.length = u.length ∧ ∃ z, OneEdit u z ∧ OneEdit v z := by
  simp only [nearRows, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨z,hu,hv⟩ | ⟨z,hu,hv⟩
  · exact ⟨(length_replacement hv).trans (length_replacement hu), z,
            replacements_sound hu, (replacements_sound hv).symm⟩
  · exact ⟨(length_insertion hv).trans (length_deletion hu), z,
            deletions_sound hu, (insertions_sound hv).symm⟩

def exactRow (n i : Nat) : Nat := asMask ((nearRows (wordAt n i)).map index)

theorem row_subset (n i j : Nat) (h : (exactRow n i).testBit j = true) :
    (conflicts n i).testBit j = true := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((asMask_bit _ _).mp h)
  apply (asMask_bit _ _).mpr
  apply List.mem_map.mpr
  apply Exists.intro v
  refine ⟨neighbors_iff.mpr ?_,rfl⟩
  simpa using nearRows_sound hv

def rowsOK (n : Nat) (g : Nat → Nat) : Bool :=
  (List.range (3^n)).all (fun i => (g i &&& exactRow n i) == g i)

theorem rowsOK_sound {n : Nat} {g : Nat → Nat} (ok : rowsOK n g = true) :
    tableOK n g = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have row := (List.all_eq_true.mp ok) i hi
  simp only [beq_iff_eq] at row ⊢
  apply Nat.eq_of_testBit_eq
  intro j
  have he := congrArg (fun t : Nat => t.testBit j) row
  cases h : (g i).testBit j with
  | false => simp [Nat.testBit_and,h]
  | true =>
    have hr : (exactRow n i).testBit j = true := by simpa [Nat.testBit_and,h] using he
    simp [Nat.testBit_and,h,row_subset n i j hr]

end TernaryEdit35
