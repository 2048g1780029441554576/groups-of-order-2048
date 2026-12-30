module

public import Gruppen2048.PcSpaceRealizes
public import Gruppen2048.PcSpaceHole
public import Gruppen2048.PcSpacePlaneKernel

/-! Maskenkarten mit einem ausgeschlossenen Unterraum. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

structure GeneralChart {d : ℕ} (K : Space.Plane d) (bs vs : List ℕ) : Prop where
  len : bs.length = d
  inj : Function.Injective (encode (d := d) bs)
  mem : ∀ a : ℕ, a ∈ vs ↔ ∃ x : Vec d, x ≠ 0 ∧ x ∉ K ∧ encode bs x = a

def GeneralValid {d : ℕ} (K : Space.Plane d) (k : ℕ) (U : Space.Plane d) : Prop :=
  Space.rankOf U = k ∧ Disjoint K U

theorem GeneralValid.outside {d k : ℕ} {K : Space.Plane d} {U : Space.Plane d} (hu : GeneralValid K k U)
    {x : Vec d} (hx : x ∈ U) (hne : x ≠ 0) : x ∉ K :=
  fun h => hne (Submodule.disjoint_def.mp hu.2 x h hx)

end Gruppen2048.PC.Plane
