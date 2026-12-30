module

public import Gruppen2048.CubicIdCount

/-! Der Wert eines Tensorschlüssels als Faserzahl: `u.value` zählt genau
die unter `P` festen intrinsischen Daten, deren Tensor mit `u.t`
übereinstimmt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic

open Gruppen2048.Binary.Third.Interval Pairing

variable {d e : ℕ} {P : First d}

namespace TensorKey

variable (u : TensorKey P e)

/-- Die Faser der Fixpunktmenge von `P` über dem Tensor des Schlüssels `u`. -/
abbrev Fiber := {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = u.t}

/-- Der Tensor eines Faserelements ist der Tensor des Schlüssels. -/
theorem fiber_tensor (z : u.Fiber) : z.val.val.t = u.t :=
  z.property

/-- Die Fixpunktbedingung, zerlegt in ihre drei Komponenten. -/
theorem fiber_fixed (z : u.Fiber) :
    (movedSpace P z.val.val.E = z.val.val.E ∧
      tensorMove P z.val.val.t = z.val.val.t) ∧
        movedDual P z.val.val.y = z.val.val.y :=
  (move_iff P z.val.val z.val.val).mp z.val.property

/-- Der Zeilenraum des Schlüssels liegt im Unterraum jedes Faserelements. -/
theorem fiber_rows_le (z : u.Fiber) : tensorRows u.t ≤ z.val.val.E := by
  have h := ((tensor_in_iff z.val.val.t z.val.val.E).mp z.val.val.inside).2
  rw [u.fiber_tensor z] at h
  exact h

/-- Das Funktional eines Faserelements ist ein zulässiger Parameter. -/
theorem fiber_mem (z : u.Fiber) : z.val.val.y ∈ u.Y := by
  have hf := z.val.val.flag
  rw [u.fiber_tensor z] at hf
  exact (mem_allowed P u.t z.val.val.y).mpr
    ⟨(u.fiber_fixed z).2, hf, (u.fiber_rows_le z).trans z.val.val.vanish⟩

/-- Ein Faserelement besteht genau aus einem zulässigen Funktional und einem
stabilen Unterraum zwischen dem Zeilenraum und dem Kern des Funktionals.
Die Gleichheit der Tensoren geht nur in Beweise ein, nicht in Daten. -/
noncomputable def fiberEquiv : u.Fiber ≃ Σ y : u.Y, (u.pair y).Spaces where
  toFun z :=
    ⟨⟨z.val.val.y, u.fiber_mem z⟩,
      ⟨z.val.val.E, u.fiber_rows_le z, z.val.val.vanish,
        (stable_iff P z.val.val.E).mpr (u.fiber_fixed z).1.1, z.val.val.dim⟩⟩
  invFun x := ⟨(u.pair x.1).assemble x.2, rfl⟩
  left_inv z :=
    Subtype.ext (Subtype.ext (Intrinsic.ext (u.fiber_tensor z).symm rfl rfl))
  right_inv _ := rfl

/-- Der Wert eines Tensorschlüssels ist die Anzahl der Fixpunkte von `P`,
deren Tensor der Tensor des Schlüssels ist. -/
theorem value_fiber (u : TensorKey P e) (he : e ≤ 6) :
    u.value =
      Nat.card {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = u.t} := by
  classical
  -- Alle beteiligten Typen sind endlich.
  let : Fintype u.Y := Fintype.ofFinite _
  let : ∀ y : u.Y, Fintype (u.pair y).Spaces := fun _ => Fintype.ofFinite _
  calc
    u.value = ∑ y : u.Y, Nat.card (u.pair y).Spaces := (u.value_eq he).symm
    _ = Nat.card (Σ y : u.Y, (u.pair y).Spaces) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = u.t} :=
      (Nat.card_congr u.fiberEquiv).symm

end TensorKey

end Gruppen2048.Binary.Third.Intrinsic
