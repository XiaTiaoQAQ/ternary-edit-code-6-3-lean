import RowTriangles
import BalancedCell
import CellModel
namespace TernaryEdit35
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def mkCell (a b : Symbol) : Cell := ⟨3*a.val+b.val, by have := a.isLt; have := b.isLt; omega⟩
def cfirst (c : Cell) : Symbol := ⟨c.val/3,by have := c.isLt; omega⟩
def clast (c : Cell) : Symbol := ⟨c.val%3,Nat.mod_lt _ (by decide)⟩

def indicator (c : Cell) (w : Word) := cellOf (index w) == c
def flag (on : Bool) : Nat := if on then 1 else 0
def countAt (c : Cell) : List Word → Nat
  | [] => 0
  | w::ws => flag (indicator c w) + countAt c ws

theorem countAt_middle (c : Cell) (C : List Word) :
    countAt c C = (middleList c (C.map index)).length := by
  induction C with
  | nil => rfl
  | cons w t ih =>
    cases h : indicator c w <;> simp [countAt,indicator,flag,middleList,List.filter_cons,indicator,ih] at h ⊢ <;> simp [h,Nat.add_comm]

def fromFive (a b : Symbol) : Word → Bool
  | [] => false
  | s::t => s==a && t.reverse.head?==some b

theorem six_digit {w : Word} (hw : w.length=6) : wordAt 6 (index w)=w := by
  rw [←hw,wordAt_index]

theorem word_index6 {w : Word} (hw : w.length=6) : index w<729 := by simpa [hw] using index_lt w

def alphabetPerm (i : Fin 6) (a : Symbol) : Symbol :=
  if i=0 then a else
  if i=1 then swapSym 1 2 a else
  if i=2 then swapSym 0 1 a else
  if i=3 then nextSym a else
  if i=4 then prevSym a else swapSym 0 2 a

def invPerm (i : Fin 6) : Fin 6 := if i=3 then 4 else if i=4 then 3 else i
theorem alphabet_inverse (i : Fin 6) (a : Symbol) : alphabetPerm (invPerm i) (alphabetPerm i a)=a :=
  (by decide : ∀ j : Fin 6, ∀ b : Symbol, alphabetPerm (invPerm j) (alphabetPerm j b)=b) i a

def permNumber (f : Fin 12) : Fin 6 := ⟨f.val%6,Nat.mod_lt _ (by decide)⟩
def movedWord (f : Fin 12) (w : Word) :=
  let renamed := w.map (alphabetPerm (permNumber f))
  if f.val<6 then renamed else renamed.reverse

def backCell (f : Fin 12) (c : Cell) : Cell :=
  let p := alphabetPerm (invPerm (permNumber f))
  if f.val<6 then mkCell (p (cfirst c)) (p (clast c)) else mkCell (p (clast c)) (p (cfirst c))


end TernaryEdit35
