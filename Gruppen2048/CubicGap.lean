module

public import Gruppen2048.CubicIndex

/-! Mindestens eine Dimension wird bereits vom Tensor belegt.
Im Fall voller Dimension ist die mittlere Schicht eindeutig. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic.Index

variable {d e : ℕ} {P : First d} (i : Index P e)

theorem positive : 0 < Module.finrank F (tensorRows i.t) := by
  rw [tensor_rows_finrank _ i.quad]
  exact Nat.pos_of_ne_zero (fun h => i.nonzero (Submodule.finrank_eq_zero.mp h))

noncomputable def gap := e - Module.finrank F (tensorRows i.t)

theorem gap_lt : i.gap < e := by
  have ha := i.positive
  have hb := i.small
  unfold gap
  omega

theorem gap_zero (hz : i.gap = 0) : Nat.card i.Spaces = 1 := by
  have he := i.small.antisymm (Nat.sub_eq_zero_iff_le.mp hz)
  let a : i.Spaces := ⟨tensorRows i.t,le_rfl,i.le,i.lower,he⟩
  have hh (E : i.Spaces) : a = E := by
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq E.property.1
      (he.trans E.property.2.2.2.symm))
  let p : Unique i.Spaces := ⟨⟨a⟩,fun E => (hh E).symm⟩
  exact Nat.card_unique

end Gruppen2048.Binary.Third.Intrinsic.Index
