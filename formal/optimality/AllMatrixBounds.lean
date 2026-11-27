import MatrixCoverDefs
import GridMatrix00Bound
import GridMatrix01Bound
import GridMatrix02Bound
import GridMatrix03Bound
import GridMatrix04Bound
import GridMatrix05Bound
import GridMatrix06Bound
import GridMatrix07Bound
import GridMatrix08Bound
import GridMatrix09Bound
import GridMatrix10Bound
import GridMatrix11Bound
import GridMatrix12Bound
import GridMatrix13Bound
import GridMatrix14Bound
import GridMatrix15Bound
import GridMatrix16Bound
import GridMatrix17Bound
import GridMatrix18Bound
import GridMatrix19Bound
import GridMatrix20Bound
import GridMatrix21Bound
import GridMatrix22Bound
import GridMatrix23Bound
import GridMatrix24Bound
import GridMatrix25Bound
import GridMatrix26Bound
import GridMatrix27Bound
import GridMatrix28Bound
import GridMatrix29Bound
import GridMatrix30Bound
import GridMatrix31Bound
import GridMatrix32Bound
import GridMatrix33Bound
import GridMatrix34Bound
import GridMatrix35Bound
import GridMatrix36Bound
import GridMatrix37Bound
import GridMatrix38Bound
import GridMatrix39Bound
import GridMatrix40Bound
import GridMatrix41Bound
import GridMatrix42Bound
import GridMatrix43Bound
import GridMatrix44Bound
import GridMatrix45Bound
import GridMatrix46Bound
import GridMatrix47Bound
import GridMatrix48Bound
import GridMatrix49Bound
import GridMatrix50Bound
import GridMatrix51Bound
import GridMatrix52Bound
import GridMatrix53Bound
import GridMatrix54Bound
import GridMatrix55Bound
import GridMatrix56Bound
import GridMatrix57Bound
import GridMatrix58Bound
import GridMatrix59Bound
import GridMatrix60Bound
import GridMatrix61Bound
import GridMatrix62Bound
import GridMatrix63Bound
import GridMatrix64Bound
import GridMatrix65Bound
import GridMatrix66Bound
import GridMatrix67Bound
import GridMatrix68Bound
import GridMatrix69Bound
import GridMatrix70Bound
import GridMatrix71Bound
import GridMatrix72Bound
import GridMatrix73Bound
import GridMatrix74Bound
import GridMatrix75Bound
import GridMatrix76Bound
import GridMatrix77Bound
import GridMatrix78Bound
import GridMatrix79Bound
namespace TernaryEdit35.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem no_representative (j : Fin 80) : matrixBound (repMatrix j) := by
  obtain ⟨i,hi⟩ := j
  match i, hi with
  | 0,_ => exact gridBound0
  | 1,_ => exact gridBound1
  | 2,_ => exact gridBound2
  | 3,_ => exact gridBound3
  | 4,_ => exact gridBound4
  | 5,_ => exact gridBound5
  | 6,_ => exact gridBound6
  | 7,_ => exact gridBound7
  | 8,_ => exact gridBound8
  | 9,_ => exact gridBound9
  | 10,_ => exact gridBound10
  | 11,_ => exact gridBound11
  | 12,_ => exact gridBound12
  | 13,_ => exact gridBound13
  | 14,_ => exact gridBound14
  | 15,_ => exact gridBound15
  | 16,_ => exact gridBound16
  | 17,_ => exact gridBound17
  | 18,_ => exact gridBound18
  | 19,_ => exact gridBound19
  | 20,_ => exact gridBound20
  | 21,_ => exact gridBound21
  | 22,_ => exact gridBound22
  | 23,_ => exact gridBound23
  | 24,_ => exact gridBound24
  | 25,_ => exact gridBound25
  | 26,_ => exact gridBound26
  | 27,_ => exact gridBound27
  | 28,_ => exact gridBound28
  | 29,_ => exact gridBound29
  | 30,_ => exact gridBound30
  | 31,_ => exact gridBound31
  | 32,_ => exact gridBound32
  | 33,_ => exact gridBound33
  | 34,_ => exact gridBound34
  | 35,_ => exact gridBound35
  | 36,_ => exact gridBound36
  | 37,_ => exact gridBound37
  | 38,_ => exact gridBound38
  | 39,_ => exact gridBound39
  | 40,_ => exact gridBound40
  | 41,_ => exact gridBound41
  | 42,_ => exact gridBound42
  | 43,_ => exact gridBound43
  | 44,_ => exact gridBound44
  | 45,_ => exact gridBound45
  | 46,_ => exact gridBound46
  | 47,_ => exact gridBound47
  | 48,_ => exact gridBound48
  | 49,_ => exact gridBound49
  | 50,_ => exact gridBound50
  | 51,_ => exact gridBound51
  | 52,_ => exact gridBound52
  | 53,_ => exact gridBound53
  | 54,_ => exact gridBound54
  | 55,_ => exact gridBound55
  | 56,_ => exact gridBound56
  | 57,_ => exact gridBound57
  | 58,_ => exact gridBound58
  | 59,_ => exact gridBound59
  | 60,_ => exact gridBound60
  | 61,_ => exact gridBound61
  | 62,_ => exact gridBound62
  | 63,_ => exact gridBound63
  | 64,_ => exact gridBound64
  | 65,_ => exact gridBound65
  | 66,_ => exact gridBound66
  | 67,_ => exact gridBound67
  | 68,_ => exact gridBound68
  | 69,_ => exact gridBound69
  | 70,_ => exact gridBound70
  | 71,_ => exact gridBound71
  | 72,_ => exact gridBound72
  | 73,_ => exact gridBound73
  | 74,_ => exact gridBound74
  | 75,_ => exact gridBound75
  | 76,_ => exact gridBound76
  | 77,_ => exact gridBound77
  | 78,_ => exact gridBound78
  | 79,_ => exact gridBound79
  | k+80,h => omega
#print axioms no_representative
end TernaryEdit35.Fast
