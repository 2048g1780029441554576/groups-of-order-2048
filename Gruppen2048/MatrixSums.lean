module

public import Gruppen2048.PairWeights
public import Gruppen2048.Vertreter
public import Gruppen2048.KernZahlen

/-! Die direkten Summen über sämtliche 13 801 Paare, einschließlich
der Kontrollrechnung für den eindimensionalen Zielraum. -/

@[expose] public section

namespace Gruppen2048.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem weights_sum1 : weights1.sum = frames 1 1 := by decide +kernel
theorem weights_sum2 : weights2.sum = frames 2 2 := by decide +kernel
theorem weights_sum3 : weights3.sum = frames 3 3 := by decide +kernel
theorem weights_sum4 : weights4.sum = frames 4 4 := by decide +kernel
theorem weights_sum5 : weights5.sum = frames 5 5 := by decide +kernel
theorem weights_sum6 : weights6.sum = frames 6 6 := by decide +kernel
theorem weights_sum7 : weights7.sum = frames 7 7 := by decide +kernel
theorem weights_sum8 : weights8.sum = frames 8 8 := by decide +kernel
theorem weights_sum9 : weights9.sum = frames 9 9 := by decide +kernel

theorem totalMatrix46 :
    sumMatrix weights4 weights6 nullities46 = 14506 * (frames 4 4 * frames 6 6) := by
  decide +kernel


theorem totalMatrix47 :
    sumMatrix weights4 weights7 nullities47 = 15110 * (frames 4 4 * frames 7 7) := by
  decide +kernel


theorem totalMatrix55 :
    sumMatrix weights5 weights5 nullities55 = 384484164 * (frames 5 5 * frames 5 5) := by
  decide +kernel


theorem totalMatrix56 :
    sumMatrix weights5 weights6 nullities56 = 6519336717 * (frames 5 5 * frames 6 6) := by
  decide +kernel


theorem totalMatrix64 :
    sumMatrix weights6 weights4 nullities64 = 47700965678 * (frames 6 6 * frames 4 4) := by
  decide +kernel


theorem totalMatrix65 :
    sumMatrix weights6 weights5 nullities65 = 201299925768204 * (frames 6 6 * frames 5 5) := by
  decide +kernel


theorem totalMatrix73 :
    sumMatrix weights7 weights3 nullities73 = 726845096 * (frames 7 7 * frames 3 3) := by
  decide +kernel


theorem totalMatrix74 :
    sumMatrix weights7 weights4 nullities74 = 1572649427310935 * (frames 7 7 * frames 4 4) := by
  decide +kernel


theorem totalMatrix82 :
    sumMatrix weights8 weights2 nullities82 = 2946 * (frames 8 8 * frames 2 2) := by
  decide +kernel


theorem totalMatrix83 :
    sumMatrix weights8 weights3 nullities83 = 367056866319 * (frames 8 8 * frames 3 3) := by
  decide +kernel


theorem totalMatrix91 :
    sumMatrix weights9 weights1 nullities91 = 14 * (frames 9 9 * frames 1 1) := by
  decide +kernel


theorem totalMatrix92 :
    sumMatrix weights9 weights2 nullities92 = 7274 * (frames 9 9 * frames 2 2) := by
  decide +kernel

end Gruppen2048.Binary
