module

public import Gruppen2048.PcSpaceDefs
public import Gruppen2048.PcBasisFactors
public import Gruppen2048.PcMaskSpan
public import Gruppen2048.PcLayerBasisCount

/-! Maskenkarten, bei denen genau eine nichttriviale Gerade ausgeschlossen ist. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

structure HoleChart (e : ℕ) (bs vs : List ℕ) : Prop where
  len : bs.length = e+1
  inj : Function.Injective (encode (d := e+1) bs)
  mem : ∀ a : ℕ, a ∈ vs ↔ ∃ x : Vec (e+1), x ≠ 0 ∧ x ≠ unit 0 ∧ encode bs x = a

def RealizesSpace {d : ℕ} (bs ys : List ℕ) (U : Space.Plane d) : Prop :=
  ∀ a : ℕ, a ∈ combos ys ↔ ∃ x : Vec d, x ∈ U ∧ encode bs x = a

def ValidSpace {e : ℕ} (k : ℕ) (U : Space.Plane (e+1)) : Prop :=
  Space.rankOf U = k ∧ unit 0 ∉ U

end Gruppen2048.PC.Plane
