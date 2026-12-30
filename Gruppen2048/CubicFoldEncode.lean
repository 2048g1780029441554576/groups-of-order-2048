module

public import Gruppen2048.CubicFoldLift
public import Gruppen2048.CubicFoldLinearity
public import Gruppen2048.CubicFoldSpace
public import Gruppen2048.CubicFoldBatch

/-! Die zulässigen Tensoren mit Bild in L werden ohne Vielfachheiten
als linearer Raum von Zeilenabbildungen dargestellt. Der Definitionsraum
hat genau die Dimension des vorgegebenen Trägers. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ} (P : First d) (L : Submodule F (Target d))

noncomputable def encode : family P L →ₗ[F] (Source L →ₗ[F] Coeffs d) where
  toFun t := rows L t.val t.property.2.1 t.property.2.2.2
  map_add' t u := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a,rfl⟩ := L.dualAnnihilator.mkQ_surjective v
    exact DFunLike.congr_fun (row_add t.val u.val t.property.2.1 u.property.2.1
      (t+u).property.2.1) a
  map_smul' c t := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a,rfl⟩ := L.dualAnnihilator.mkQ_surjective v
    exact DFunLike.congr_fun (row_smul c t.val t.property.2.1 (c • t).property.2.1) a

theorem encode_injective : Function.Injective (encode P L) := by
  intro t u h
  refine Subtype.ext (row_injective t.val u.val t.property.2.1 u.property.2.1 ?_)
  exact LinearMap.ext fun v => DFunLike.congr_fun h (L.dualAnnihilator.mkQ v)

theorem encode_range (t : family P L) :
    LinearMap.range (encode P L t) = tensorRows t.val :=
  rows_range L t.val t.property.2.1 t.property.2.2.2

noncomputable abbrev space := LinearMap.range (encode P L)

noncomputable def coord : family P L ≃ₗ[F] space P L :=
  LinearEquiv.ofInjective (encode P L) (encode_injective P L)

theorem coord_range (t : family P L) :
    LinearMap.range (coord P L t).val = tensorRows t.val := encode_range P L t

theorem stable_rows (t : family P L) :
    Stable (changeCoeffs P 1) (tensorRows t.val) := by
  have h := tensorMove_inside P ((tensor_in_iff t.val (tensorRows t.val)).mpr
    ⟨t.property.2.1,le_rfl⟩)
  rw [t.property.2.2.1] at h
  have hle := ((tensor_in_iff _ _).mp h).2
  exact (Intrinsic.stable_iff _ _).mpr (Submodule.eq_of_le_of_finrank_eq hle
    (movedSpace_dim P (tensorRows t.val)).symm).symm

theorem stable_space (r : space P L) :
    Stable (changeCoeffs P 1) (LinearMap.range r.val) := by
  obtain ⟨t,rfl⟩ := (coord P L).surjective r
  rw [coord_range]
  exact stable_rows P L t

theorem plane_mono {J K : Submodule F (Target d)} (h : J ≤ K) :
    Plane.planeRestrictions P J ≤ Plane.planeRestrictions P K := by
  refine sup_le_sup_left ?_ _
  apply Submodule.span_mono
  rintro a ⟨p,hp,m,rfl⟩
  exact ⟨p,h hp,m,rfl⟩

theorem space_le {K : Submodule F (Target d)} (h : L ≤ K) (r : space P L) :
    LinearMap.range r.val ≤ Plane.planeRestrictions P K := by
  obtain ⟨t,rfl⟩ := (coord P L).surjective r
  rw [coord_range]
  refine le_trans ?_ (plane_mono P (t.property.2.2.2.trans h))
  rw [← restrictions_span P t.val t.property.1 t.property.2.1]
  exact le_sup_left.trans le_sup_left

theorem plane_stable (y : (Plane.planeRestrictions P L).dualAnnihilator) :
    Stable (changeCoeffs P 1) (LinearMap.ker y.val) := by
  have hy := y.property
  rw [Submodule.mem_dualAnnihilator] at hy
  have h : movedDual P y.val = y.val := by
    apply (motion_le_ker_iff P y.val).mp
    have hle : LinearMap.range ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id)
        ≤ Plane.planeRestrictions P L := le_sup_left
    exact fun x hx => LinearMap.mem_ker.mpr (hy x (hle hx))
  intro x hx
  rw [LinearMap.mem_ker, (movedDual_iff _ _ _).mp h]
  exact hx

end Gruppen2048.Binary.Third.Pairing.Fold
