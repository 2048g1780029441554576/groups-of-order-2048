module

public import Gruppen2048.CentralCert
public import Gruppen2048.Vertreter

/-! Mit zentraltest.py erzeugte und im Lean-Kernel geprüfte Stabilisatorketten. -/

@[expose] public section

namespace Gruppen2048.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def centralCodes1 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩]]

private theorem centralSlice1_0 :
    CentralBits.checks 1 ((matrices1.zip weights1).drop 0)
      (centralCodes1.drop 0) = true := by decide +kernel

theorem centralBounds1 : CentralBounds 1 matrices1 weights1 := by
  apply CentralBits.centralBounds centralCodes1
  exact centralSlice1_0

private def centralCodes2 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩],
  [⟨1, [true, true], 0, 2⟩]]

private theorem centralSlice2_0 :
    CentralBits.checks 2 ((matrices2.zip weights2).drop 0)
      (centralCodes2.drop 0) = true := by decide +kernel

theorem centralBounds2 : CentralBounds 2 matrices2 weights2 := by
  apply CentralBits.centralBounds centralCodes2
  exact centralSlice2_0

private def centralCodes3 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩],
  [⟨1, [true, true, false], 0, 3⟩],
  [⟨1, [true, false, true], 0, 3⟩]]

private theorem centralSlice3_0 :
    CentralBits.checks 3 ((matrices3.zip weights3).drop 0)
      (centralCodes3.drop 0) = true := by decide +kernel

theorem centralBounds3 : CentralBounds 3 matrices3 weights3 := by
  apply CentralBits.centralBounds centralCodes3
  exact centralSlice3_0

private def centralCodes4 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩],
  [⟨1, [true, true], 1, 4⟩],
  [⟨1, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true, true, true], 0, 4⟩]]

private theorem centralSlice4_0 :
    CentralBits.checks 4 ((matrices4.zip weights4).drop 0)
      (centralCodes4.drop 0) = true := by decide +kernel

theorem centralBounds4 : CentralBounds 4 matrices4 weights4 := by
  apply CentralBits.centralBounds centralCodes4
  exact centralSlice4_0

private def centralCodes5 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩],
  [⟨1, [true], 4, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true], 0, 3⟩],
  [⟨1, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, false, true, true, true], 0, 5⟩]]

private theorem centralSlice5_0 :
    CentralBits.checks 5 (((matrices5.zip weights5).drop 0).take 24)
      ((centralCodes5.drop 0).take 24) = true := by decide +kernel

private theorem centralSlice5_24 :
    CentralBits.checks 5 ((matrices5.zip weights5).drop 24)
      (centralCodes5.drop 24) = true := by decide +kernel

theorem centralBounds5 : CentralBounds 5 matrices5 weights5 := by
  apply CentralBits.centralBounds centralCodes5
  apply CentralBits.checks_join centralSlice5_0
  exact centralSlice5_24

private def centralCodes6 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 1, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 1, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, true], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩],
  [⟨1, [true], 5, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true], 0, 2⟩],
  [⟨1, [true, true], 2, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false], 0, 3⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, true], 0, 3⟩],
  [⟨1, [true, true, false], 1, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, true], 0, 3⟩],
  [⟨1, [true, false, true], 1, 6⟩],
  [⟨1, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true, false, true, false, true, true], 0, 6⟩]]

private theorem centralSlice6_0 :
    CentralBits.checks 6 (((matrices6.zip weights6).drop 0).take 24)
      ((centralCodes6.drop 0).take 24) = true := by decide +kernel

private theorem centralSlice6_24 :
    CentralBits.checks 6 (((matrices6.zip weights6).drop 24).take 24)
      ((centralCodes6.drop 24).take 24) = true := by decide +kernel

private theorem centralSlice6_48 :
    CentralBits.checks 6 ((matrices6.zip weights6).drop 48)
      (centralCodes6.drop 48) = true := by decide +kernel

theorem centralBounds6 : CentralBounds 6 matrices6 weights6 := by
  apply CentralBits.centralBounds centralCodes6
  apply CentralBits.checks_join centralSlice6_0
  apply CentralBits.checks_join centralSlice6_24
  exact centralSlice6_48

private def centralCodes7 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 1, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 2, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 1, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 1, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 1, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 2, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 1, 2⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, true], 0, 2⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true], 0, 1⟩],
  [⟨1, [true], 6, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true, false], 0, 3⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, false, true], 0, 3⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true, false, false, false, false, false], 0, 7⟩],
  [⟨1, [true, false, false, true, false, false, false], 0, 7⟩],
  [⟨1, [true, true, true, true, false, false, false], 0, 7⟩],
  [⟨1, [true, false, false, false, true, false, false], 0, 7⟩],
  [⟨1, [true, false, true, true, true, false, false], 0, 7⟩],
  [⟨1, [true, true, true, false, false, true, false], 0, 7⟩],
  [⟨1, [true, true, false, true, false, true, false], 0, 7⟩],
  [⟨1, [true, false, false, true, true, true, false], 0, 7⟩],
  [⟨1, [true, true, true, true, true, true, false], 0, 7⟩],
  [⟨1, [true, false, false, false, false, false, true], 0, 7⟩],
  [⟨1, [true, true, false, true, false, false, true], 0, 7⟩],
  [⟨1, [true, true, false, false, true, false, true], 0, 7⟩],
  [⟨1, [true, false, true, false, true, false, true], 0, 7⟩],
  [⟨1, [true, false, true, false, false, true, true], 0, 7⟩],
  [⟨1, [true, true, true, true, false, true, true], 0, 7⟩],
  [⟨1, [true, false, false, false, true, true, true], 0, 7⟩],
  [⟨1, [true, true, true, false, true, true, true], 0, 7⟩],
  [⟨1, [true, false, true, true, true, true, true], 0, 7⟩]]

private theorem centralSlice7_0 :
    CentralBits.checks 7 (((matrices7.zip weights7).drop 0).take 24)
      ((centralCodes7.drop 0).take 24) = true := by decide +kernel

private theorem centralSlice7_24 :
    CentralBits.checks 7 (((matrices7.zip weights7).drop 24).take 24)
      ((centralCodes7.drop 24).take 24) = true := by decide +kernel

private theorem centralSlice7_48 :
    CentralBits.checks 7 (((matrices7.zip weights7).drop 48).take 24)
      ((centralCodes7.drop 48).take 24) = true := by decide +kernel

private theorem centralSlice7_72 :
    CentralBits.checks 7 (((matrices7.zip weights7).drop 72).take 24)
      ((centralCodes7.drop 72).take 24) = true := by decide +kernel

private theorem centralSlice7_96 :
    CentralBits.checks 7 ((matrices7.zip weights7).drop 96)
      (centralCodes7.drop 96) = true := by decide +kernel

theorem centralBounds7 : CentralBounds 7 matrices7 weights7 := by
  apply CentralBits.centralBounds centralCodes7
  apply CentralBits.checks_join centralSlice7_0
  apply CentralBits.checks_join centralSlice7_24
  apply CentralBits.checks_join centralSlice7_48
  apply CentralBits.checks_join centralSlice7_72
  exact centralSlice7_96

private def centralCodes8 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 1, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 1, 4⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 2, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, false, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, false, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, false, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, false, true, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, true, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, false, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, false, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, true, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, true, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, false, false, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, false, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, true, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, false, true, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, false, false, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, false, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, false, true, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, true, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, true, true, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 1, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 1, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true], 1, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 1, 4⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 2, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false], 1, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true], 1, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 1, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true], 1, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 1, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 2, 3⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 3, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true], 1, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 2, 3⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true], 1, 2⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true], 6, 7⟩, ⟨128, [true], 0, 1⟩],
  [⟨1, [true], 7, 8⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, false], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false], 1, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, false, true], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true], 1, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true], 1, 4⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true], 2, 6⟩, ⟨64, [true, true], 0, 2⟩],
  [⟨1, [true, true], 3, 8⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true, false, false], 1, 8⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, false, false, true], 1, 8⟩],
  [⟨1, [true, true, true, true], 0, 4⟩, ⟨16, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true, true, true], 1, 8⟩],
  [⟨1, [true, true, false, true, true, false, false, false], 0, 8⟩],
  [⟨1, [true, false, true, true, true, false, false, false], 0, 8⟩],
  [⟨1, [true, true, false, true, false, true, false, false], 0, 8⟩],
  [⟨1, [true, false, true, true, false, true, false, false], 0, 8⟩],
  [⟨1, [true, false, false, true, true, true, false, false], 0, 8⟩],
  [⟨1, [true, true, true, true, true, true, false, false], 0, 8⟩],
  [⟨1, [true, false, true, true, false, false, true, false], 0, 8⟩],
  [⟨1, [true, true, true, true, true, false, true, false], 0, 8⟩],
  [⟨1, [true, true, false, false, false, true, true, false], 0, 8⟩],
  [⟨1, [true, false, true, false, false, true, true, false], 0, 8⟩],
  [⟨1, [true, false, false, true, false, true, true, false], 0, 8⟩],
  [⟨1, [true, false, false, false, true, true, true, false], 0, 8⟩],
  [⟨1, [true, true, true, false, true, true, true, false], 0, 8⟩],
  [⟨1, [true, true, false, true, true, true, true, false], 0, 8⟩],
  [⟨1, [true, true, true, false, false, false, false, true], 0, 8⟩],
  [⟨1, [true, true, false, true, false, false, false, true], 0, 8⟩],
  [⟨1, [true, false, true, true, false, false, false, true], 0, 8⟩],
  [⟨1, [true, true, true, true, true, false, false, true], 0, 8⟩],
  [⟨1, [true, true, false, false, false, true, false, true], 0, 8⟩],
  [⟨1, [true, false, false, true, false, true, false, true], 0, 8⟩],
  [⟨1, [true, false, false, false, true, true, false, true], 0, 8⟩],
  [⟨1, [true, false, true, true, true, true, false, true], 0, 8⟩],
  [⟨1, [true, true, false, false, false, false, true, true], 0, 8⟩],
  [⟨1, [true, true, true, true, false, false, true, true], 0, 8⟩],
  [⟨1, [true, true, true, false, true, false, true, true], 0, 8⟩],
  [⟨1, [true, false, true, true, true, false, true, true], 0, 8⟩],
  [⟨1, [true, true, true, false, false, true, true, true], 0, 8⟩],
  [⟨1, [true, true, false, false, true, true, true, true], 0, 8⟩],
  [⟨1, [true, false, true, false, true, true, true, true], 0, 8⟩],
  [⟨1, [true, false, false, true, true, true, true, true], 0, 8⟩]]

private theorem centralSlice8_0 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 0).take 24)
      ((centralCodes8.drop 0).take 24) = true := by decide +kernel

private theorem centralSlice8_24 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 24).take 24)
      ((centralCodes8.drop 24).take 24) = true := by decide +kernel

private theorem centralSlice8_48 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 48).take 24)
      ((centralCodes8.drop 48).take 24) = true := by decide +kernel

private theorem centralSlice8_72 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 72).take 24)
      ((centralCodes8.drop 72).take 24) = true := by decide +kernel

private theorem centralSlice8_96 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 96).take 24)
      ((centralCodes8.drop 96).take 24) = true := by decide +kernel

private theorem centralSlice8_120 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 120).take 24)
      ((centralCodes8.drop 120).take 24) = true := by decide +kernel

private theorem centralSlice8_144 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 144).take 24)
      ((centralCodes8.drop 144).take 24) = true := by decide +kernel

private theorem centralSlice8_168 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 168).take 24)
      ((centralCodes8.drop 168).take 24) = true := by decide +kernel

private theorem centralSlice8_192 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 192).take 24)
      ((centralCodes8.drop 192).take 24) = true := by decide +kernel

private theorem centralSlice8_216 :
    CentralBits.checks 8 (((matrices8.zip weights8).drop 216).take 24)
      ((centralCodes8.drop 216).take 24) = true := by decide +kernel

private theorem centralSlice8_240 :
    CentralBits.checks 8 ((matrices8.zip weights8).drop 240)
      (centralCodes8.drop 240) = true := by decide +kernel

theorem centralBounds8 : CentralBounds 8 matrices8 weights8 := by
  apply CentralBits.centralBounds centralCodes8
  apply CentralBits.checks_join centralSlice8_0
  apply CentralBits.checks_join centralSlice8_24
  apply CentralBits.checks_join centralSlice8_48
  apply CentralBits.checks_join centralSlice8_72
  apply CentralBits.checks_join centralSlice8_96
  apply CentralBits.checks_join centralSlice8_120
  apply CentralBits.checks_join centralSlice8_144
  apply CentralBits.checks_join centralSlice8_168
  apply CentralBits.checks_join centralSlice8_192
  apply CentralBits.checks_join centralSlice8_216
  exact centralSlice8_240

private def centralCodes9 : List (List CentralBits.Code) := [
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 1, 4⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 2, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 1, 4⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true], 1, 4⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, false, false, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, true, false, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, true, false, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, false, true, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, true, true, false, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, false, false, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, true, false, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, true, true, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, true, true, true, false], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, false, false, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, true, false, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, false, false, true, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, false, true, false, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, false, false, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, true, false, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, false, false, true, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, true, true, false, true, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true], 0, 1⟩, ⟨4, [true, false, true, true, true, true, true], 0, 7⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, true], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, true], 1, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 0, 2⟩, ⟨8, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 1, 4⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 2, 6⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true], 3, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false], 0, 3⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true], 0, 3⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false], 0, 4⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false], 0, 4⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false], 0, 4⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false], 1, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true], 0, 4⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true], 0, 4⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true], 1, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true], 0, 4⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true], 1, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, true, false, false, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, true, false, false, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, false, true, false, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, false, true, false, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, true, true, false, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, true, true, false, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, false, false, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, true, false, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, false, true, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, false, false, true, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, false, true, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, false, true, true, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, true, true, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, true, true, true, false], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, false, false, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, true, false, false, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, false, false, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, true, false, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, false, true, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, false, true, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, false, true, true, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, true, true, false, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, false, false, true, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, true, false, false, true, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, true, false, true, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, true, true, false, true, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, true, false, false, true, true, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, true, false, false, true, true, true, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, true, false, true, true, true, true], 0, 8⟩],
  [⟨1, [true], 0, 1⟩, ⟨2, [true, false, false, true, true, true, true, true], 0, 8⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 1, 4⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true], 2, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false], 1, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true], 1, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 0, 1⟩, ⟨8, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 1, 2⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true], 1, 2⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 1, 4⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true], 1, 4⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, false, false, false, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, true, false, false, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, true, false, false, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, false, true, false, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, true, true, false, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, false, false, true, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, true, false, true, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, true, true, true, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, true, true, true, false], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, false, false, false, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, true, false, false, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, false, false, true, false, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, false, true, false, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, false, false, true, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, true, false, true, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, false, false, true, true, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, true, true, false, true, true, true], 0, 7⟩],
  [⟨1, [true], 1, 2⟩, ⟨4, [true, false, true, true, true, true, true], 0, 7⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 0, 1⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true], 1, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 1, 2⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true], 1, 2⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true], 2, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true], 2, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 0, 2⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 1, 4⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true], 2, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false], 1, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, true], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, true], 1, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true], 2, 3⟩, ⟨8, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 0, 1⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true], 1, 2⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 1, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 2, 3⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 2, 3⟩, ⟨128, [true], 1, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 2, 3⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true], 3, 4⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true], 3, 4⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 0, 1⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true], 1, 2⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 1, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 2, 3⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true], 3, 4⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, true], 0, 2⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, true], 1, 4⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true], 4, 5⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true], 0, 1⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true], 1, 2⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true], 2, 3⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true], 5, 6⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true], 6, 7⟩, ⟨128, [true], 0, 1⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 6, 7⟩, ⟨128, [true], 1, 2⟩],
  [⟨1, [true], 6, 7⟩, ⟨128, [true, true], 0, 2⟩],
  [⟨1, [true], 7, 8⟩, ⟨256, [true], 0, 1⟩],
  [⟨1, [true], 8, 9⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true], 0, 2⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false], 0, 3⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, true, false, false], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, false, false, true], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true], 0, 3⟩, ⟨32, [true, true, true, true], 0, 4⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, false, false, false, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, true, false, false, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, true, false, false, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, false, true, false, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, true, true, false, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, false, false, true, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, true, false, true, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, true, true, true, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, true, true, true, false], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, false, false, false, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, true, false, false, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, false, false, true, false, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, false, true, false, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, false, false, true, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, true, false, true, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, false, false, true, true, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, true, true, false, true, true, true], 0, 7⟩],
  [⟨1, [true, true], 0, 2⟩, ⟨4, [true, false, true, true, true, true, true], 0, 7⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true], 0, 2⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, true], 1, 4⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, true], 2, 6⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true, true], 2, 6⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, true], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, true], 1, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true, true, false], 0, 3⟩, ⟨8, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true, true, false], 1, 6⟩, ⟨64, [true, true, false], 0, 3⟩],
  [⟨1, [true, true, false], 1, 6⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, true, false], 2, 9⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, true], 0, 3⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, false, false, false, false], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, false, true, false, false], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, true, false, true, false], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, false, true, true, false], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, false, false, false, true], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, true, false, false, true], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, true, true, false, true], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, true, false, false, true, true], 0, 6⟩],
  [⟨1, [true, false, true], 0, 3⟩, ⟨8, [true, false, true, false, true, true], 0, 6⟩],
  [⟨1, [true, false, true], 1, 6⟩, ⟨64, [true, false, true], 0, 3⟩],
  [⟨1, [true, false, true], 2, 9⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, true, false, false], 0, 4⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, false, false, true], 0, 4⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, true, true, true], 0, 4⟩, ⟨16, [true, false, true, false, false], 0, 5⟩],
  [⟨1, [true, true, true, true], 0, 4⟩, ⟨16, [true, false, false, true, false], 0, 5⟩],
  [⟨1, [true, true, true, true], 0, 4⟩, ⟨16, [true, true, true, true, false], 0, 5⟩],
  [⟨1, [true, true, true, true], 0, 4⟩, ⟨16, [true, true, true, false, true], 0, 5⟩],
  [⟨1, [true, true, true, true], 0, 4⟩, ⟨16, [true, true, false, true, true], 0, 5⟩],
  [⟨1, [true, true, true, true], 0, 4⟩, ⟨16, [true, false, true, true, true], 0, 5⟩],
  [⟨1, [true, true, false, false, false, false, false, false, false], 0, 9⟩],
  [⟨1, [true, false, false, false, true, false, false, false, false], 0, 9⟩],
  [⟨1, [true, true, true, false, true, false, false, false, false], 0, 9⟩],
  [⟨1, [true, true, false, true, true, false, false, false, false], 0, 9⟩],
  [⟨1, [true, false, false, false, false, true, false, false, false], 0, 9⟩],
  [⟨1, [true, false, true, true, false, true, false, false, false], 0, 9⟩],
  [⟨1, [true, true, false, false, true, true, false, false, false], 0, 9⟩],
  [⟨1, [true, true, false, true, false, false, true, false, false], 0, 9⟩],
  [⟨1, [true, false, false, true, true, false, true, false, false], 0, 9⟩],
  [⟨1, [true, true, true, true, true, false, true, false, false], 0, 9⟩],
  [⟨1, [true, false, true, false, false, true, true, false, false], 0, 9⟩],
  [⟨1, [true, false, false, true, false, true, true, false, false], 0, 9⟩],
  [⟨1, [true, true, true, true, false, true, true, false, false], 0, 9⟩],
  [⟨1, [true, true, true, false, true, true, true, false, false], 0, 9⟩],
  [⟨1, [true, false, true, true, true, true, true, false, false], 0, 9⟩],
  [⟨1, [true, true, true, false, false, false, false, true, false], 0, 9⟩],
  [⟨1, [true, false, true, false, true, false, false, true, false], 0, 9⟩],
  [⟨1, [true, false, false, true, true, false, false, true, false], 0, 9⟩],
  [⟨1, [true, true, false, false, false, true, false, true, false], 0, 9⟩],
  [⟨1, [true, false, true, false, false, true, false, true, false], 0, 9⟩],
  [⟨1, [true, true, true, true, false, true, false, true, false], 0, 9⟩],
  [⟨1, [true, true, true, false, true, true, false, true, false], 0, 9⟩],
  [⟨1, [true, false, true, true, true, true, false, true, false], 0, 9⟩],
  [⟨1, [true, true, true, true, false, false, true, true, false], 0, 9⟩],
  [⟨1, [true, false, false, false, true, false, true, true, false], 0, 9⟩],
  [⟨1, [true, true, false, true, true, false, true, true, false], 0, 9⟩],
  [⟨1, [true, false, true, false, true, true, true, true, false], 0, 9⟩],
  [⟨1, [true, false, false, true, true, true, true, true, false], 0, 9⟩],
  [⟨1, [true, false, false, false, false, false, false, false, true], 0, 9⟩],
  [⟨1, [true, true, false, false, true, false, false, false, true], 0, 9⟩],
  [⟨1, [true, false, true, false, true, false, false, false, true], 0, 9⟩],
  [⟨1, [true, true, true, true, true, false, false, false, true], 0, 9⟩],
  [⟨1, [true, true, false, false, false, true, false, false, true], 0, 9⟩],
  [⟨1, [true, false, false, false, true, true, false, false, true], 0, 9⟩],
  [⟨1, [true, true, false, true, true, true, false, false, true], 0, 9⟩],
  [⟨1, [true, false, false, true, false, false, true, false, true], 0, 9⟩],
  [⟨1, [true, true, true, true, false, false, true, false, true], 0, 9⟩],
  [⟨1, [true, true, false, true, true, false, true, false, true], 0, 9⟩],
  [⟨1, [true, false, false, false, false, true, true, false, true], 0, 9⟩],
  [⟨1, [true, true, false, true, false, true, true, false, true], 0, 9⟩],
  [⟨1, [true, false, true, true, false, true, true, false, true], 0, 9⟩],
  [⟨1, [true, true, false, false, true, true, true, false, true], 0, 9⟩],
  [⟨1, [true, true, true, true, true, true, true, false, true], 0, 9⟩],
  [⟨1, [true, false, true, false, false, false, false, true, true], 0, 9⟩],
  [⟨1, [true, true, true, true, false, false, false, true, true], 0, 9⟩],
  [⟨1, [true, false, false, false, false, true, false, true, true], 0, 9⟩],
  [⟨1, [true, false, true, false, true, true, false, true, true], 0, 9⟩],
  [⟨1, [true, false, false, true, true, true, false, true, true], 0, 9⟩],
  [⟨1, [true, true, true, false, false, false, true, true, true], 0, 9⟩],
  [⟨1, [true, true, false, true, false, false, true, true, true], 0, 9⟩],
  [⟨1, [true, false, true, true, false, false, true, true, true], 0, 9⟩],
  [⟨1, [true, false, true, false, true, false, true, true, true], 0, 9⟩],
  [⟨1, [true, false, false, true, true, false, true, true, true], 0, 9⟩],
  [⟨1, [true, true, false, false, false, true, true, true, true], 0, 9⟩],
  [⟨1, [true, false, false, true, false, true, true, true, true], 0, 9⟩],
  [⟨1, [true, true, false, true, true, true, true, true, true], 0, 9⟩]]

private theorem centralSlice9_0 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 0).take 24)
      ((centralCodes9.drop 0).take 24) = true := by decide +kernel

private theorem centralSlice9_24 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 24).take 24)
      ((centralCodes9.drop 24).take 24) = true := by decide +kernel

private theorem centralSlice9_48 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 48).take 24)
      ((centralCodes9.drop 48).take 24) = true := by decide +kernel

private theorem centralSlice9_72 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 72).take 24)
      ((centralCodes9.drop 72).take 24) = true := by decide +kernel

private theorem centralSlice9_96 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 96).take 24)
      ((centralCodes9.drop 96).take 24) = true := by decide +kernel

private theorem centralSlice9_120 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 120).take 24)
      ((centralCodes9.drop 120).take 24) = true := by decide +kernel

private theorem centralSlice9_144 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 144).take 24)
      ((centralCodes9.drop 144).take 24) = true := by decide +kernel

private theorem centralSlice9_168 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 168).take 24)
      ((centralCodes9.drop 168).take 24) = true := by decide +kernel

private theorem centralSlice9_192 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 192).take 24)
      ((centralCodes9.drop 192).take 24) = true := by decide +kernel

private theorem centralSlice9_216 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 216).take 24)
      ((centralCodes9.drop 216).take 24) = true := by decide +kernel

private theorem centralSlice9_240 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 240).take 24)
      ((centralCodes9.drop 240).take 24) = true := by decide +kernel

private theorem centralSlice9_264 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 264).take 24)
      ((centralCodes9.drop 264).take 24) = true := by decide +kernel

private theorem centralSlice9_288 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 288).take 24)
      ((centralCodes9.drop 288).take 24) = true := by decide +kernel

private theorem centralSlice9_312 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 312).take 24)
      ((centralCodes9.drop 312).take 24) = true := by decide +kernel

private theorem centralSlice9_336 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 336).take 24)
      ((centralCodes9.drop 336).take 24) = true := by decide +kernel

private theorem centralSlice9_360 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 360).take 24)
      ((centralCodes9.drop 360).take 24) = true := by decide +kernel

private theorem centralSlice9_384 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 384).take 24)
      ((centralCodes9.drop 384).take 24) = true := by decide +kernel

private theorem centralSlice9_408 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 408).take 24)
      ((centralCodes9.drop 408).take 24) = true := by decide +kernel

private theorem centralSlice9_432 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 432).take 24)
      ((centralCodes9.drop 432).take 24) = true := by decide +kernel

private theorem centralSlice9_456 :
    CentralBits.checks 9 (((matrices9.zip weights9).drop 456).take 24)
      ((centralCodes9.drop 456).take 24) = true := by decide +kernel

private theorem centralSlice9_480 :
    CentralBits.checks 9 ((matrices9.zip weights9).drop 480)
      (centralCodes9.drop 480) = true := by decide +kernel

theorem centralBounds9 : CentralBounds 9 matrices9 weights9 := by
  apply CentralBits.centralBounds centralCodes9
  apply CentralBits.checks_join centralSlice9_0
  apply CentralBits.checks_join centralSlice9_24
  apply CentralBits.checks_join centralSlice9_48
  apply CentralBits.checks_join centralSlice9_72
  apply CentralBits.checks_join centralSlice9_96
  apply CentralBits.checks_join centralSlice9_120
  apply CentralBits.checks_join centralSlice9_144
  apply CentralBits.checks_join centralSlice9_168
  apply CentralBits.checks_join centralSlice9_192
  apply CentralBits.checks_join centralSlice9_216
  apply CentralBits.checks_join centralSlice9_240
  apply CentralBits.checks_join centralSlice9_264
  apply CentralBits.checks_join centralSlice9_288
  apply CentralBits.checks_join centralSlice9_312
  apply CentralBits.checks_join centralSlice9_336
  apply CentralBits.checks_join centralSlice9_360
  apply CentralBits.checks_join centralSlice9_384
  apply CentralBits.checks_join centralSlice9_408
  apply CentralBits.checks_join centralSlice9_432
  apply CentralBits.checks_join centralSlice9_456
  exact centralSlice9_480

end Gruppen2048.Binary
