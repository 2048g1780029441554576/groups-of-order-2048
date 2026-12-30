module

public import Gruppen2048.PcSliceRank
public import Gruppen2048.PcMaskEncode
public import Gruppen2048.PcLayerModel

/-! Graphen von linearen Abbildungen von fünf auf drei Koordinaten.
Die letzte Koordinate der 16 Parameter homogenisiert die Graphen. -/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

abbrev Param := Slice (15 : Fin 16)

def col (x : Vec 16) (j : Fin 5) : Vec 8 :=
  fun i => if hi : i.val < 3 then x ⟨j.val * 3 + i.val, by omega⟩
           else if i.val = 3 + j.val then x 15 else 0

def evalG (x : Vec 16) (y : Vec 5) : Vec 8 :=
  ∑ j : Fin 5, y j • col x j

def high (z : Vec 8) : Vec 5 := fun j => z ⟨3 + j.val, by omega⟩

def rowBits (bs : List ℕ) (x : Vec 16) : List ℕ :=
  (List.finRange 5).map (fun j => encode bs (col x j))

end Gruppen2048.PC.Graph
