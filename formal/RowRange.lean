import EditRows
import QuotaSearch

namespace TernaryEdit35

def rowBand (n : Nat) (g : Nat → Nat) (o : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (g (o+k) &&& exactRow n (o+k) == g (o+k)) && rowBand n g o k

theorem rowBand_sound {n : Nat} {g : Nat → Nat} {o k : Nat}
    (hb : rowBand n g o k = true) {i : Nat} (hl : o ≤ i) (hu : i < o+k) :
    (g i &&& exactRow n i) == g i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [rowBand, Bool.and_eq_true] at hb
    by_cases hi : i = o+k
    · simpa [hi] using hb.1
    · exact ih hb.2 (by omega)

theorem blocks_table {n : Nat} {g : Nat → Nat}
    (h : ∀ i, i < 3^n → (g i &&& exactRow n i) == g i) : tableOK n g = true :=
  rowsOK_sound (List.all_eq_true.mpr (fun i hi => h i (List.mem_range.mp hi)))

end TernaryEdit35
