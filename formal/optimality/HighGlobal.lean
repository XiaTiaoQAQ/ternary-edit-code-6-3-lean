import ThirteenRegistry
import FourteenUpper
import HighThirteenCheck
import RowPatternBank
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0

theorem thirteen_prevents_36
    (catalog : ∀ {T : List Word}, Admissible 5 T → T.length=13 → Listed reg13.entries (codeBits T))
    (checked : OnRange (fun i => high13Check i=true) 0 821520)
    {C : List Word} (hc : Admissible 6 C) (length : C.length=36) (high : 13≤headCount 0 C)
    (order : headCount 2 C≤headCount 1 C) : False := by
  have limit (a : Symbol) : headCount a C≤13 := by
    by_cases up : 14≤headCount a C
    · have := no_36_with_fourteen C a hc up
      omega
    · omega
  obtain ⟨i,hi,pin⟩ := represented_suffix reg13 catalog hc 0 high
  have tests := checked i (Nat.zero_le _) hi
  simp only [high13Check,Bool.and_eq_true] at tests
  have sum := head_sum hc.lengths
  have top := limit 0
  have second := limit 1
  rw [length] at sum
  by_cases raised : 13≤headCount 1 C
  · have bound := direct_check_bound tests.2 hc pin raised
    omega
  · have twelve : 12≤headCount 1 C := by omega
    have bound := direct_check_bound tests.1 hc pin twelve
    omega

theorem all_heads_twelve
    (catalog : ∀ {T : List Word}, Admissible 5 T → T.length=13 → Listed reg13.entries (codeBits T))
    (checked : OnRange (fun i => high13Check i=true) 0 821520)
    {C : List Word} (hc : Admissible 6 C) (length : C.length=36) : ∀ a,headCount a C=12 := by
  have upper (a : Symbol) : headCount a C≤12 := by
    apply Nat.le_of_not_gt
    intro seed
    let D := renameCode a 0 C
    have hd : Admissible 6 D := hc.swap a 0
    have dl : D.length=36 := by simpa only [D,length_swap] using length
    have zero : swapSym a 0 0=a := (by decide : ∀ x : Symbol, swapSym x 0 0=x) a
    have h0 : 13≤headCount 0 D := by simpa only [D,head_swap,zero] using seed
    by_cases ord : headCount 2 D≤headCount 1 D
    · exact thirteen_prevents_36 catalog checked hd dl h0 ord
    · apply thirteen_prevents_36 catalog checked (hd.swap 1 2)
      · simpa only [length_swap] using dl
      · simpa only [head_swap,show swapSym 1 2 0=0 by decide] using h0
      · simp only [head_swap,show swapSym 1 2 2=1 by decide,show swapSym 1 2 1=2 by decide]
        omega
  have sum := head_sum hc.lengths
  rw [length] at sum
  have h0 := upper 0
  have h1 := upper 1
  have h2 := upper 2
  intro a
  have choices := (by decide : ∀ a : Symbol,a=0 ∨ a=1 ∨ a=2) a
  rcases choices with rfl|rfl|rfl <;> omega
#print axioms all_heads_twelve
end TernaryEdit35.Fast
