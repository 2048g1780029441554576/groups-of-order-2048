module

public import Gruppen2048.LayerSwitchFlags
public import Gruppen2048.LayerSwitchRows
public import Gruppen2048.CubicSupportScore

/-! Die freien Zeilen parametrisieren die Ebene im Quotienten nach
dem Bild der Marke. Einschließlich des Falls ohne freie Zeile. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Wide
open scoped Classical
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 500000
variable {d e h w : ℕ} {s : Family d e}

namespace Rooms
variable (m : Mark s)

abbrev W := (solveSpace s) ⧸ m.val.core

theorem dimension {U : Submodule F (solveSpace s)} (hU : m.val.core ≤ U) :
    Module.finrank F (U.map m.val.core.mkQ) + Module.finrank F m.val.core =
      Module.finrank F U := by
  have hd := LinearMap.finrank_range_add_finrank_ker (m.val.core.mkQ.comp U.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe hU).finrank_eq] at hd
  exact hd

theorem range_dim {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (U : Submodule F X) : U ∈ Set.range (fun f : Rows.Family (Vec w) X =>
      LinearMap.range f.val) ↔ Module.finrank F U = w := by
  constructor
  · rintro ⟨f,rfl⟩
    rw [LinearMap.finrank_range_of_inj f.property,Module.finrank_fin_fun]
  · intro hu
    let a := LinearEquiv.ofFinrankEq (R := F) (Vec w) U (by rw [hu,Module.finrank_fin_fun])
    refine ⟨⟨U.subtype.comp a.toLinearMap,Subtype.val_injective.comp a.injective⟩,?_⟩
    change LinearMap.range (U.subtype.comp a.toLinearMap) = U
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]

variable (hw : w + Module.finrank F m.val.core = h)

noncomputable def lower (hw : w + Module.finrank F m.val.core = h) :
    Rooms m h ≃ Rows.Space (Vec w) (W m) where
  toFun U := ⟨U.val.val.map m.val.core.mkQ,
    (range_dim _).mpr (Nat.add_right_cancel ((dimension m U.property).trans
      (U.val.property.trans hw.symm)))⟩
  invFun U :=
    let V := Submodule.comapMkQRelIso m.val.core U.val
    have hu : V.val.map m.val.core.mkQ = U.val :=
      (Submodule.comapMkQRelIso m.val.core).symm_apply_apply U.val
    ⟨⟨V.val,by rw [← dimension m V.property,hu,(range_dim _).mp U.property,hw]⟩,V.property⟩
  left_inv U := Subtype.ext (Subtype.ext (congrArg (fun q : Set.Ici m.val.core => q.val)
    ((Submodule.comapMkQRelIso m.val.core).apply_symm_apply ⟨U.val.val,U.property⟩)))
  right_inv U := Subtype.ext ((Submodule.comapMkQRelIso m.val.core).symm_apply_apply U.val)

variable (L : solveSpace s ≃ₗ[F] solveSpace s) (hL : m.val.core.map L.toLinearMap = m.val.core)

noncomputable def quotient (hL : m.val.core.map L.toLinearMap = m.val.core) :=
  Submodule.Quotient.equiv m.val.core m.val.core L hL

theorem stable (hw : w + Module.finrank F m.val.core = h)
    (hL : m.val.core.map L.toLinearMap = m.val.core) (U : Rooms m h) :
    (lower m hw U).val.map (quotient m L hL).toLinearMap = (lower m hw U).val ↔
      U.val.val.map L.toLinearMap = U.val.val := by
  change (U.val.val.map m.val.core.mkQ).map _ = U.val.val.map m.val.core.mkQ ↔ _
  have eq : (quotient m L hL).toLinearMap.comp m.val.core.mkQ =
      m.val.core.mkQ.comp L.toLinearMap := by rfl
  rw [← Submodule.map_comp,eq,Submodule.map_comp]
  refine ⟨fun he => ?_,fun he => by rw [he]⟩
  have hu : m.val.core ≤ U.val.val.map L.toLinearMap :=
    hL.ge.trans (Submodule.map_mono U.property)
  exact congrArg Subtype.val ((Submodule.comapMkQRelIso m.val.core).symm.injective
    (show (Submodule.comapMkQRelIso m.val.core).symm ⟨_,hu⟩ =
      (Submodule.comapMkQRelIso m.val.core).symm ⟨_,U.property⟩ from he))

theorem fixed [Fintype (Vec w ≃ₗ[F] Vec w)] [Fintype (Rows.Family (Vec w) (W m))]
    [Fintype (Rooms m h)] [Fintype (Rows.Space (Vec w) (W m))]
    (hw : w + Module.finrank F m.val.core = h)
    (hL : m.val.core.map L.toLinearMap = m.val.core) (mass : Rooms m h → ℕ) :
    Nat.card (Vec w ≃ₗ[F] Vec w) *
      (∑ U : Rooms m h, if U.val.val.map L.toLinearMap = U.val.val then mass U else 0) =
    ∑ R : Vec w ≃ₗ[F] Vec w, ∑ f : Rows.Family (Vec w) (W m),
      if Rows.change f R = Rows.act (quotient m L hL) f then
        mass ((lower m hw).symm (Rows.spanOf f)) else 0 := by
  rw [← Rows.fixed_rows (quotient m L hL) (fun U => mass ((lower m hw).symm U))]
  congr 1
  apply Fintype.sum_equiv (lower m hw)
  intro U
  simp only [Equiv.symm_apply_apply,stable m L hw hL]

#print axioms lower
#print axioms stable
#print axioms fixed
end Rooms
end Gruppen2048.Binary.Fourth.Layer.Switch
