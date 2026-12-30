module

public import Gruppen2048.QuarticTransport
public import Gruppen2048.CubicLinePairs
public import Gruppen2048.CubicIntervalLinear

/-! Quotient of each family of quadratic lifts by all central shears. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model Third.Pairing Third.Interval

variable {M : Type} [AddCommGroup M] {d e h : ℕ}
    {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} {u : L.Law B t} {s : Family d e}
    {f : Layers.Model u → Layers.Model u → V 1}
    {T : Vec h →ₗ[F] Vec 1} {C : ActionData d h 1}

def topSpace (s : Family d e) (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1) :=
  middleSpace s ⊔ LinearMap.range (shearMap T C)

abbrev Fibre (s : Family d e) (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1) :=
  Coeffs d ⧸ topSpace s T C

theorem transport_refl (s : Family d e) (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1) :
    transportSpace s (LinearEquiv.refl F _) T C = topSpace s T C := by
  have he : changeCoeffs (LinearEquiv.refl F (Vec d)).symm 1 = LinearMap.id :=
    LinearMap.ext fun q => changeColumns_refl q
  rw [transportSpace,he,LinearMap.id_comp]
  rfl

theorem fibre_iff (hf : FactorModel.IsNormalizedCocycle f) (hu : Over u s) (hB : Full L.square B)
    (hT : ∀ z, T z = (square f z).toAdd)
    (hC : ∀ (x : Layers.Model u) z, C x.val.1 z = (bracket f z x).toAdd)
    (p q : Coeffs d) :
    (∃ l, Marked (shift_law hf p) (shift_law hf q) (shear u l)) ↔
      (Submodule.Quotient.mk p : Fibre s T C) = Submodule.Quotient.mk q := by
  have he := transport_iff (P := LinearEquiv.refl F _) (fun _ => rfl)
    hf hf (mixed_refl f) hu hB hT hC p q
  rw [error_refl hf,zero_add,transport_refl,
    show changeCoeffs (LinearEquiv.refl F (Vec d)).symm 1 q = q from changeColumns_refl q] at he
  rw [Submodule.Quotient.eq]
  exact he

theorem quotient_card (W : Submodule F (Coeffs d)) :
    Nat.card (Coeffs d ⧸ W) = 2 ^ (Module.finrank F (Coeffs d) - Module.finrank F W) := by
  rw [card_eq_two_pow_finrank,← Submodule.finrank_quotient_add_finrank W,
    Nat.add_sub_cancel]

theorem coeffs_seven : Module.finrank F (Coeffs 7) = 28 :=
  (coeffCodec places_good7).finrank_eq.trans (finrank_vec_frames 28)

theorem marked_7211 (s : Family 7 2) : Nat.card (MarkedSpace s) = 67108864 := by
  rw [MarkedSpace,quotient_card,coeffs_seven,middle_finrank]
  decide +kernel

theorem fibre_card (s : Family d e) (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1) :
    Nat.card (Fibre s T C) =
      2 ^ (Module.finrank F (Coeffs d) - Module.finrank F (topSpace s T C)) :=
  quotient_card _

end Gruppen2048.Binary.Fourth
