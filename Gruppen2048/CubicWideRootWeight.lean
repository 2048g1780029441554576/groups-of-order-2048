module

public import Gruppen2048.CubicWideTransport
public import Gruppen2048.CubicWideBaseMass
public import Gruppen2048.CubicWitnessExact

/-! The weights on middle spaces count ordered tensor families with
precisely that support. Their sum has already been determined by moments. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Moment

variable {d r h : ℕ}

def rootMiddle (a : Root d r h) : Middle d r := ⟨a.val.E,a.val.dim⟩

abbrev RootAbove (h : ℕ) (E : Middle d r) := {a : Root d r h // rootMiddle a = E}

noncomputable def rootWeight (h : ℕ) (E : Middle d r) := Nat.card (RootAbove h E)

theorem rootWeight_sum (d r h : ℕ) :
    (∑ᶠ E : Middle d r, rootWeight h E) = Nat.card (Root d r h) := by
  classical
  let : Fintype (Middle d r) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,card_total_fibers rootMiddle]
  rfl

def moveRoot (g : Changes d h) (a : Root d r h) : Root d r h :=
  ⟨g • a.val,by rw [Base.rows_move,a.property]; rfl⟩

theorem rootWeight_move (h : ℕ) (P : First d) (E : Middle d r) :
    rootWeight h (P • E) = rootWeight h E := by
  let g : Changes d h := (P,1)
  let eqv : Root d r h ≃ Root d r h := {
    toFun := moveRoot g
    invFun := moveRoot g⁻¹
    left_inv := fun a => Subtype.ext (inv_smul_smul g a.val)
    right_inv := fun a => Subtype.ext (smul_inv_smul g a.val) }
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv eqv fun a => ?_
  exact (show P • rootMiddle a = P • E ↔ rootMiddle a = E from
    (MulAction.toPerm P).injective.eq_iff).symm

def asMiddle (s : Family d r) : Middle d r := ⟨middleSpace s,middle_finrank s⟩

theorem root_stabilizer (s : Family d r) :
    Nat.card (MulAction.stabilizer (First d) (asMiddle s)) = Nat.card (parent s) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun hp => congrArg Subtype.val hp,fun hp => Subtype.ext hp⟩)

#print axioms rootWeight_sum
#print axioms rootWeight_move

end Gruppen2048.Binary.Third.Wide
