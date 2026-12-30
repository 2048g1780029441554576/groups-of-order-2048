module

public import Gruppen2048.LayerOffsetKer
public import Gruppen2048.LayerProjection

/-! Die lineare Abbildung R auf dem ganzen Kern der Schermatrix
nach jeder Projektion, die J eliminiert. Treue wird nicht verlangt. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (x : Lower r)
    {Y : Type} [AddCommGroup Y] [Module F Y] (π : (Pair d → Vec k) →ₗ[F] Y)
    (hj : J A.s 1 r.T r.C ≤ LinearMap.ker π)

noncomputable def restValue (u : Rest r) := π (o.has_offset x u).choose

include hj in
theorem restValue_eq (u : Rest r) {p : Pair d → Vec k} (hp : o.Offset x u.val.1 u.val.2.1 p) :
    o.restValue x π u = π p := by
  have he := LinearMap.mem_ker.mp (hj ((o.has_offset x u).choose_spec.unique hp))
  rw [map_sub,sub_eq_zero] at he
  exact he

include hj in
theorem restValue_zero : o.restValue x π 0 = 0 :=
  (o.restValue_eq x π hj 0 ((o.offset_zero x 0).mpr (Submodule.zero_mem _))).trans (map_zero _)

noncomputable def restMap (hj : J A.s 1 r.T r.C ≤ LinearMap.ker π) : Rest r →ₗ[F] Y where
  toFun := o.restValue x π
  map_add' u v := by
    have hh := (o.has_offset x u).choose_spec.add (o.has_offset x v).choose_spec
    exact (o.restValue_eq x π hj (u+v) hh).trans (map_add π _ _)
  map_smul' c u := by
    rcases scalar_cases c with rfl | rfl
    · rw [zero_smul,RingHom.id_apply,zero_smul,o.restValue_zero x π hj]
    · rw [one_smul,RingHom.id_apply,one_smul]

theorem restMap_apply (u : Rest r) {p : Pair d → Vec k} (hp : o.Offset x u.val.1 u.val.2.1 p) :
    o.restMap x π hj u = π p := o.restValue_eq x π hj u hp

theorem rest_image : LinearMap.range (o.restMap x π hj) = (o.periods x).map π := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,(o.has_offset x u).choose_spec.mem,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨u,hu⟩ := (o.periods_iff_rest x p).mp hp
    exact ⟨u,o.restMap_apply x π hj u hu⟩

theorem rest_exact (u : Rest r) (p : Pair d → Vec k) :
    o.restMap x (J A.s 1 r.T r.C).mkQ (by rw [Submodule.ker_mkQ]) u =
      (J A.s 1 r.T r.C).mkQ p ↔ o.Offset x u.val.1 u.val.2.1 p := by
  let q := (o.has_offset x u).choose
  have hq : o.Offset x u.val.1 u.val.2.1 q := (o.has_offset x u).choose_spec
  constructor
  · intro he
    change (J A.s 1 r.T r.C).mkQ q = _ at he
    have hm := he.symm
    rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at hm
    have hh := ((o.offset_zero x _).mpr hm).add hq
    rwa [zero_add,zero_add,sub_add_cancel] at hh
  · exact o.restMap_apply x _ _ u

#print axioms rest_image
#print axioms rest_exact

end Gruppen2048.Binary.Fourth.Layer.Start
