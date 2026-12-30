module

public import Gruppen2048.PcSpaceSmall
import Mathlib.Tactic.FinCases

/-! Die ersten drei kartesischen Potenzen als Tupel. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

private def asSingle (V : Type) : (Fin 1 → V) ≃ V where
  toFun v := v 0
  invFun x := fun _ => x
  left_inv v := by funext i; fin_cases i; rfl
  right_inv _ := rfl

private def asPair (V : Type) : (Fin 2 → V) ≃ V × V where
  toFun v := (v 0,v 1)
  invFun u := ![u.1,u.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def asTriple (V : Type) : (Fin 3 → V) ≃ V × V × V where
  toFun v := (v 0,v 1,v 2)
  invFun u := ![u.1,u.2.1,u.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem single_card (P : Vec d → Prop) :
    Nat.card {v : Fin 1 → Vec d // P (v 0)} = singles P :=
  Nat.card_congr (Equiv.subtypeEquiv (asSingle (Vec d)) (fun _ => Iff.rfl))

theorem pair_card (P : Vec d → Vec d → Prop) :
    Nat.card {v : Fin 2 → Vec d // P (v 0) (v 1)} = pairs P :=
  Nat.card_congr (Equiv.subtypeEquiv (asPair (Vec d)) (fun _ => Iff.rfl))

theorem triple_card (P : Vec d → Vec d → Vec d → Prop) :
    Nat.card {v : Fin 3 → Vec d // P (v 0) (v 1) (v 2)} = triples P :=
  Nat.card_congr (Equiv.subtypeEquiv (asTriple (Vec d)) (fun _ => Iff.rfl))

end Gruppen2048.Binary.Space
