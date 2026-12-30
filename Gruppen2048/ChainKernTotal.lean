module

public import Gruppen2048.ChainKernOrb0
public import Gruppen2048.ChainKernOrb1
public import Gruppen2048.ChainKernOrb2
public import Gruppen2048.ChainKernPack0p0
public import Gruppen2048.ChainKernPack0p1
public import Gruppen2048.ChainKernPack1p0
public import Gruppen2048.ChainKernPack1p1
public import Gruppen2048.ChainKernPack1p2
public import Gruppen2048.ChainKernPack2p0
public import Gruppen2048.ChainKernPack2p1
public import Gruppen2048.ChainKernPack2p2
public import Gruppen2048.ChainKernPack2p3
public import Gruppen2048.ChainKernPack2p4
public import Gruppen2048.ChainKernPack2p5
public import Gruppen2048.ChainKernPack2p6
public import Gruppen2048.ChainKernPack2p7

/-! Klassen skalarer Kozykel für [5,3,1,1,1]. Erzeugt von ketten/kern/summe53.py. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Flat

set_option maxRecDepth 100000
set_option Elab.async false

theorem all0 : Cells 0 forms0 := (.append cells0_0 cells0_1)

theorem all1 : Cells 1 forms1 := (.append cells1_0 (.append cells1_1 cells1_2))

theorem all2 : Cells 2 forms2 := (.append cells2_0 (.append cells2_1 (.append cells2_2 (.append cells2_3 (.append cells2_4 (.append cells2_5 (.append cells2_6 cells2_7)))))))

def forms (y : Typ) : List (ℕ × ℕ) := if y = 0 then forms0 else if y = 1 then forms1 else forms2

theorem labels53 : Nat.card (Labels 5 3 1) = 81025 := by
  rw [card_cells forms (fun y => ?_) fun y => ?_]
  · decide +kernel
  · match y with
    | 0 => exact all0
    | 1 => exact all1
    | 2 => exact all2
  · match y with
    | 0 => exact ⟨_,_,orbs0⟩
    | 1 => exact ⟨_,_,orbs1⟩
    | 2 => exact ⟨_,_,orbs2⟩

end Gruppen2048.Chain.Two
