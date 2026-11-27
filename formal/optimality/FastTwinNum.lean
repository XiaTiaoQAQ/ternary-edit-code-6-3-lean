import TwinSearch
import FastBanks
import Graph5
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
def graph5Bank := cache 243 row5
def graph5At (v : Nat) := graph5Bank[v]?.getD (row5 v)
def crossRow (a b v : Nat) :=
  asMask ((List.range 243).filter (fun u => (graph6At (a+3*v)).testBit (b+3*u)))
def crossBank (a b : Nat) := cache 243 (crossRow a b)
def cross01Bank := crossBank 0 1
def cross02Bank := crossBank 0 2
def cross12Bank := crossBank 1 2
def cross01At (v : Nat) := cross01Bank[v]?.getD (crossRow 0 1 v)
def cross02At (v : Nat) := cross02Bank[v]?.getD (crossRow 0 2 v)
def cross12At (v : Nat) := cross12Bank[v]?.getD (crossRow 1 2 v)
def filterRow (pick bans : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,_,p => p
  | f+1,m,p =>
    if m=0 then p else
    let v := pick m
    if m.testBit v then filterRow pick bans f (without m (1<<<v)) (without p (bans v)) else p

def directCheck (seed k cap : Nat) := excludeTwin graph5At cross12At chooseLowest cap k
  (filterRow chooseLowest cross01At 13 seed (fullMask 5))
  (filterRow chooseLowest cross02At 13 seed (fullMask 5))
end TernaryEdit35.Fast
