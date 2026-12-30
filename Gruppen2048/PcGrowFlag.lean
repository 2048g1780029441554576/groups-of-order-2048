module

public import Gruppen2048.PcFlagCover

/-! Eine Fahne um eine Maske ergänzen. Von der Nebenklasse des neuen Vektors
wird nur das kleinste Element berücksichtigt. -/

@[expose] public section

namespace Gruppen2048.PC

def growFlag (vs bs : List ℕ) : List (List ℕ) :=
  (vs.filter fun x => (combos bs).tail.all (fun a =>
    decide (x < (x ^^^ a)) && vs.contains (x ^^^ a))).map (fun x => x :: bs)

end Gruppen2048.PC
