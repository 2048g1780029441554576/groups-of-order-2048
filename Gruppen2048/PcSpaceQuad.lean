module

public import Gruppen2048.PcSpaceProducts
public import Gruppen2048.PcSpaceCycl
public import Gruppen2048.PcSpaceTuple
import Mathlib.Tactic.FinCases

/-! Vier Spalten für die Vertreter von GL(4,2). -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

noncomputable def quads (P : Vec d → Vec d → Vec d → Vec d → Prop) :=
  Nat.card {u : Vec d × Vec d × Vec d × Vec d // P u.1 u.2.1 u.2.2.1 u.2.2.2}

private def asQuad (V : Type) : (Fin 4 → V) ≃ V × V × V × V where
  toFun v := (v 0,v 1,v 2,v 3)
  invFun u := ![u.1,u.2.1,u.2.2.1,u.2.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem quad_card (P : Vec d → Vec d → Vec d → Vec d → Prop) :
    Nat.card {v : Fin 4 → Vec d // P (v 0) (v 1) (v 2) (v 3)} = quads P :=
  Nat.card_congr (Equiv.subtypeEquiv (asQuad (Vec d)) (fun _ => Iff.rfl))

end Gruppen2048.Binary.Space
