module

public import Gruppen2048.PcSquares
public import Gruppen2048.PcBase22

/-!
# Zwei Paare von Geschwistergruppen mit verschiedener Quadratzahl

Bei den beiden Erweiterungen der Ordnung 1024 unterscheiden sich die
Anzahlen der Quadrate um eins. Dasselbe gilt für die beiden angegebenen
Erweiterungen der zweiten Gruppe auf Ordnung 2048.
-/

@[expose] public section

namespace Gruppen2048.PC

set_option maxHeartbeats 0

theorem numSquares_130 :
    numSquares (liftCode (liftCode (liftCode (liftCode (liftCode
      (liftCode (base22 5) 522) 16410) 1048634) 134217850) 34359738618)
        17592186044920) = 130 := by decide +kernel

theorem numSquares_129 :
    numSquares (liftCode (liftCode (liftCode (liftCode (liftCode
      (liftCode (base22 5) 522) 16410) 1048634) 134217850) 34359738618)
        17592186044922) = 129 := by decide +kernel

theorem numSquares_258 :
    numSquares (liftCode (liftCode (liftCode (liftCode (liftCode (liftCode
      (liftCode (base22 5) 522) 16410) 1048634) 134217850) 34359738618)
        17592186044922) 18014398509483000) = 258 := by decide +kernel

theorem numSquares_257 :
    numSquares (liftCode (liftCode (liftCode (liftCode (liftCode (liftCode
      (liftCode (base22 5) 522) 16410) 1048634) 134217850) 34359738618)
        17592186044922) 18014398509483002) = 257 := by decide +kernel

end Gruppen2048.PC
