module

public import Gruppen2048.PcSpaceRealizes
public import Gruppen2048.PcSpaceHole
public import Gruppen2048.PcSpacePlaneKernel

/-! Maskenkarten mit einer ausgeschlossenen Ebene. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

structure FlatChart (e : ℕ) (bs vs : List ℕ) : Prop where
  len : bs.length = e+2
  inj : Function.Injective (encode (d := e+2) bs)
  mem : ∀ a : ℕ, a ∈ vs ↔ ∃ x : Vec (e+2), x ≠ 0 ∧ x ∉ (Space.dropTwo e).ker ∧ encode bs x = a

def FlatValid {e : ℕ} (k : ℕ) (U : Space.Plane (e+2)) : Prop :=
  Space.rankOf U = k ∧ Disjoint (Space.dropTwo e).ker U

theorem FlatValid.outside {e k : ℕ} {U : Space.Plane (e+2)} (hu : FlatValid k U)
    {x : Vec (e+2)} (hx : x ∈ U) (hne : x ≠ 0) : x ∉ (Space.dropTwo e).ker :=
  fun h => hne (Submodule.disjoint_def.mp hu.2 x h hx)

end Gruppen2048.PC.Plane
