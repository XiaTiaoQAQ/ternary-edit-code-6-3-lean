import FastGrid
import Graph4
import Graph6
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cache {α : Type} (n : Nat) (f : Nat → α) : Array α := Array.ofFn (fun i : Fin n => f i.val)

theorem cache_hit {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (h : i<n) (fallback : α) :
    ((cache n f)[i]?).getD fallback = f i := by simp [cache,Array.getElem?_ofFn,h]

def graph4Bank := cache 81 row4
def graph6Bank := cache 729 row6
def graph4At (v : Nat) := graph4Bank[v]?.getD (row4 v)
def graph6At (v : Nat) := graph6Bank[v]?.getD (row6 v)

theorem graph4_eq (v : Nat) : graph4At v=row4 v := by
  simp only [graph4At,graph4Bank,cache,Array.getElem?_ofFn];split <;> rfl

theorem graph6_eq (v : Nat) : graph6At v=row6 v := by
  simp only [graph6At,graph6Bank,cache,Array.getElem?_ofFn];split <;> rfl

def makeTier (k : Nat) := (patterns graph4At 81 k (2^81-1)).reverse.toArray
def tiers := cache 8 makeTier
def tier (k : Nat) : Array Nat := tiers[k]?.getD #[]
def tierRegistry (k : Nat) : Registry := ⟨(tier k).size,fun _ => 0,fun i => (tier k)[i]?.getD 0⟩
def tierFulls := cache 8 (fun k => 2^(tier k).size-1)
def tierFull (k : Nat) := tierFulls[k]?.getD 0

def localWords (fuel mask : Nat) : List Nat := match fuel with
  | 0 => []
  | f+1 =>
    if mask=0 then [] else
    let v := chooseLowest mask
    if mask.testBit v then v :: localWords f (without mask (1<<<v)) else []

theorem localWords_mem (f p : Nat) {v : Nat} (hv : v∈localWords f p) : p.testBit v=true := by
  induction f generalizing p with
  | zero => contradiction
  | succ f ih =>
    simp only [localWords] at hv
    split at hv
    · contradiction
    · split at hv
      next h =>
        rcases List.mem_cons.mp hv with rfl | mem
        · exact h
        · have b := ih _ mem;exact (Bool.and_eq_true_iff.mp (without_testBit .. ▸ b)).1
      next => contradiction

def wordsAt (k : Nat) := cache (tier k).size (fun i => localWords 7 ((tierRegistry k).entry i))
def allWords := cache 8 wordsAt
def words (k i : Nat) : List Nat := (allWords[k]?.getD #[])[i]?.getD []

def mark (k u : Nat) := asMask ((List.range (tier k).size).filter (fun i => ((tierRegistry k).entry i).testBit u))
def marks := cache 8 (fun k => cache 81 (mark k))
def occurrence (k u : Nat) := (marks[k]?.getD #[])[u]?.getD 0

def makeBans (k : Nat) := cache 9 (fun c => cache 9 (fun d => cache 81 (fun v =>
  deniedByWord graph6At (fun _ => occurrence k) ⟨c%9,Nat.mod_lt _ (by decide)⟩ v ⟨d%9,Nat.mod_lt _ (by decide)⟩)))
def bans := cache 8 makeBans
def ban (k : Nat) (c : Cell) (v : Nat) (d : Cell) : Nat :=
  (((bans[k]?.getD #[])[c.val]?.getD #[])[d.val]?.getD #[])[v]?.getD 0

def support (ks : Cell → Nat) : Support := fun c i d =>
  without (tierFull (ks d)) (joinedBits ((words (ks c) i).map (fun v => ban (ks d) c v d)))

def popWidth := 19360
def maskPop := 2^popWidth-1
def stripes1 := maskPop/3
def stripes2 := maskPop/5
def stripes4 := maskPop/17
def stripes8 := maskPop/257
def population (v : Nat) :=
  let a := v-((v>>>1) &&& stripes1)
  let b := (a &&& stripes2)+((a>>>2) &&& stripes2)
  let c := (b+(b>>>4)) &&& stripes4
  ((c+(c>>>8)) &&& stripes8)%65535

def chooseDomainAux : List Domain → Nat → Nat → Nat → Nat
  | [],_,_,chosen => chosen
  | d::ds,i,best,chosen =>
    let count := population d.choices
    if count≤1 then i else
    if count<best then chooseDomainAux ds (i+1) count i else chooseDomainAux ds (i+1) best chosen

def chooseDomain (ds : List Domain) := chooseDomainAux ds 0 20000 0

def starting (ks : Cell → Nat) (c : Cell) (v : Nat) : List Domain :=
  (cellIds.filter (fun d => d != c)).map (fun d => ⟨d,support ks c v d⟩)

def gridAt (ks : Cell → Nat) (c : Cell) (v : Nat) :=
  fastGrid (support ks) Nat.log2 chooseDomain 20000 8 (starting ks c v)

def gridMatrixAt (p : Array Nat) (c : Cell) (i : Nat) :=
  gridAt (fun d => p[d.val]?.getD 0) c i

end TernaryEdit35.Fast
