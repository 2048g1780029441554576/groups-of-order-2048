module

public import Gruppen2048.PcSpaceFixed
public import Gruppen2048.ProbeBits

/-!
# Kleine Basiswechsel

Bei Schichtdimension höchstens drei lässt sich der Beitrag der verknüpften
linearen Abbildungen durch Polynome in der Zielmatrix berechnen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

noncomputable def solutions (g : BasisChange d) (p : List Bool) : ℕ :=
  2 ^ probeNullity g (coefficients p)

theorem solutions_card (g : BasisChange d) (p : List Bool) :
    solutions g p = Nat.card {x : Vec d // probeFun g (coefficients p) x = 0} := by
  have he : Nat.card (probe g (coefficients p)).ker =
      Nat.card {x : Vec d // probeFun g (coefficients p) x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (mem_probe_ker g (coefficients p)))
  rw [← he,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]
  rfl

noncomputable def singles (P : Vec d → Prop) := Nat.card {x : Vec d // P x}

noncomputable def pairs (P : Vec d → Vec d → Prop) :=
  Nat.card {u : Vec d × Vec d // P u.1 u.2}

noncomputable def triples (P : Vec d → Vec d → Vec d → Prop) :=
  Nat.card {u : Vec d × Vec d × Vec d // P u.1 u.2.1 u.2.2}

end Gruppen2048.Binary.Space
