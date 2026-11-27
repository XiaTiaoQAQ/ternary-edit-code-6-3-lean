import Std
namespace TernaryEdit35.Fast
theorem thirteen_head_shapes (a b c : Nat) (sum : a+b+c=13) (o1 : b≤a) (o2 : c≤b)
    (max : a≤7) (no75 : ¬(7≤a ∧ 5≤b)) :
    (a=7 ∧ b=4 ∧ c=2) ∨
    (a=7 ∧ b=3 ∧ c=3) ∨
    (a=6 ∧ b=6 ∧ c=1) ∨
    (a=6 ∧ b=5 ∧ c=2) ∨
    (a=6 ∧ b=4 ∧ c=3) ∨
    (a=5 ∧ b=5 ∧ c=3) ∨
    (a=5 ∧ b=4 ∧ c=4) := by
  have av : a=7 ∨ a=6 ∨ a=5 := by omega
  rcases av with ha | ha | ha
  · have bv : b=4 ∨ b=3 := by omega
    rcases bv with hb | hb
    · exact Or.inl ⟨ha,hb,by omega⟩
    · exact Or.inr (Or.inl ⟨ha,hb,by omega⟩)
  · have bv : b=6 ∨ b=5 ∨ b=4 := by omega
    rcases bv with hb | hb | hb
    · exact Or.inr (Or.inr (Or.inl ⟨ha,hb,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hb,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hb,by omega⟩))))
  · have bv : b=5 ∨ b=4 := by omega
    rcases bv with hb | hb
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hb,by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨ha,hb,by omega⟩))))))
end TernaryEdit35.Fast
