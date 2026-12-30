module

public import Gruppen2048.QuarticFlatManyOrigin

/-! An affine correction preserving the polar data also preserves the reduced quadratic form. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {e : ℕ} {q : Coeffs e} {B : BasisChange e}

theorem polar_map {q' : Coeffs e} (h : ∀ w, Scalar.value q' (B w) = Scalar.value q w)
    (u v) : polar q' (B u) (B v) = polar q u v := by
  have hh := h (u+v)
  rw [map_add,diag_add,diag_add,h,h] at hh
  exact add_left_cancel hh

theorem rad_map {q' : Coeffs e} (h : ∀ w, Scalar.value q' (B w) = Scalar.value q w)
    {u} (hu : polar q u = 0) : polar q' (B u) = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := B.surjective v
  rw [polar_map h,hu,LinearMap.zero_apply,LinearMap.zero_apply]

theorem bit_map {q' : Coeffs e} (h : ∀ w, Scalar.value q' (B w) = Scalar.value q w)
    {u} (hu : polar q u = 0) : bit q' (B u) = bit q u := by
  rw [bit_rad _ (rad_map h hu),bit_rad _ hu,h]

theorem polar_self (q : Coeffs e) (u) : polar q u u = 0 := tensor_add_self _

theorem shift_range (h : ∀ w, Scalar.value q (B w) = Scalar.value q w)
    {z} (hz : ∀ w, polar q z (B w) = bit q (B w) + bit q w) :
    ∃ t, polar q (B t + t) = polar q z := by
  let L := (polar q).comp (B.toLinearMap + LinearMap.id)
  suffices polar q z ∈ LinearMap.range L from this
  apply (dual_mem_range_iff L _).mpr
  intro v hv
  obtain ⟨w,rfl⟩ := B.surjective v
  have hu : polar q (B w + w) = 0 := by
    apply LinearMap.ext
    intro u
    rw [map_add,LinearMap.add_apply,polar_symm q (B w),polar_symm q w,add_comm]
    have he : polar q (B u + u) (B w) = 0 := hv u
    rwa [map_add,LinearMap.add_apply,polar_map h] at he
  have he := diag_add q (B w) w
  have hw := LinearMap.congr_fun hu w
  rw [map_add,LinearMap.add_apply,polar_self,add_zero,LinearMap.zero_apply] at hw
  rw [h,tensor_add_self,hw,add_zero] at he
  rw [hz,← map_add,bit_rad _ hu,he]

theorem shift_value (h : ∀ w, Scalar.value q (B w) = Scalar.value q w)
    {z} (hz : ∀ w, polar q z (B w) = bit q (B w) + bit q w) :
    Scalar.value q z = bit q z := by
  obtain ⟨t,ht⟩ := shift_range h hz
  have hn : polar q (B t+t+z) = 0 := by rw [map_add,ht,lineMap_double]
  have hv := hz t
  rw [← ht,map_add,LinearMap.add_apply,polar_self,zero_add,polar_symm] at hv
  have he := bit_rad q hn
  rw [map_add,map_add,diag_add,ht,polar_self,add_zero,diag_add,h,tensor_add_self,zero_add,hv] at he
  exact (add_left_cancel he).symm

theorem reduced_eq (h : ∀ w, Scalar.value q (B w) = Scalar.value q w)
    {x y} (he : ∀ w, polar q y (B w) + bit q (B w) = polar q x w + bit q w) :
    Scalar.value q y + bit q y = Scalar.value q x + bit q x := by
  have hh (w) : polar q (y + B x) (B w) = bit q (B w) + bit q w := by
    rw [map_add,LinearMap.add_apply,polar_map h]
    linear_combination (norm := ring_nf) he w
    simp [show (2 : F) = 0 by decide +kernel]
  have hu := shift_value h hh
  have hv := he x
  rw [polar_self,zero_add] at hv
  rw [diag_add,h,map_add] at hu
  linear_combination (norm := ring_nf) hu - hv
  simp [show (2 : F) = 0 by decide +kernel]

end Gruppen2048.Binary.Fourth.Flat.Base.Many
