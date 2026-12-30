module

public import Gruppen2048.QuarticFibre
public import Gruppen2048.QuarticPlane
public import Gruppen2048.CubicLineMap

/-! The two possible shear images in dimension one. In the flat case
with two middle generators the entire middle space is redundant. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Next

open Third Third.Pairing

variable {d e : ℕ} {A : Datum d e 1} (r : Next A 1)

theorem cyclic_shear (ht : r.T = LinearMap.id) (l : Vec d →ₗ[F] Vec 1) :
    shearMap r.T r.C l = lineForm r.character (toField.comp l) := by
  apply diag_injective
  funext x
  rw [shearMap_diag,ht,LinearMap.id_apply,r.scalar,lineForm_diag]
  apply toField_inj
  rw [map_add,map_smul,smul_eq_mul,toField_from]
  rfl

theorem cyclic_image (ht : r.T = LinearMap.id) :
    LinearMap.range (shearMap r.T r.C) = LinearMap.range (lineLinear r.character) := by
  ext q
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨_,(r.cyclic_shear ht l).symm⟩
  · rintro ⟨l,rfl⟩
    exact ⟨fromField.comp l,r.cyclic_shear ht _⟩

theorem flat_shear (ht : r.T = 0) (l : Vec d →ₗ[F] Vec 1) :
    shearMap r.T r.C l = productCol r.character (toField.comp l) := by
  apply diag_injective
  funext x
  rw [shearMap_diag,ht,LinearMap.zero_apply,zero_add,r.scalar,diag_productCol]
  apply toField_inj
  rw [map_smul,smul_eq_mul,toField_from]
  rfl

theorem flat_injective (ht : r.T = 0) : Function.Injective (shearMap r.T r.C) := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr fun l hl => ?_
  have h (x : Vec d) (hx : r.character x = 1) : l x = 0 := by
    have hh := rfl (a := diag (shearMap r.T r.C l) x)
    conv_lhs at hh => rw [shearMap_diag,ht,LinearMap.zero_apply,zero_add,r.scalar,hx,one_smul]
    rwa [LinearMap.mem_ker.mp hl,diag_zero] at hh
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (show (r.character : Vec d → F) ≠ 0 from
    fun he => r.flat_character ht (LinearMap.ext (congrFun he)))
  have hx1 := (scalar_cases (r.character x)).resolve_left hx
  apply LinearMap.ext
  intro v
  rcases scalar_cases (r.character v) with hv | hv
  · have hh := h (v+x) (by rw [map_add,hv,hx1,zero_add])
    rwa [map_add,h x hx1,add_zero] at hh
  · exact h v hv

variable {A : Datum d 2 1} (r : Next A 1)

theorem flat_space (ht : r.T = 0) :
    topSpace A.s r.T r.C = LinearMap.range (shearMap r.T r.C) := by
  obtain ⟨p,_,hp⟩ := r.flat_middle ht
  apply sup_eq_right.mpr
  intro q hq
  change q ∈ (middleSpace A.s : Set (Coeffs d)) at hq
  rw [hp] at hq
  obtain ⟨l,rfl⟩ := hq
  exact ⟨fromField.comp (l.comp p),r.flat_shear ht _⟩

theorem flat_dimension (ht : r.T = 0) : Module.finrank F (topSpace A.s r.T r.C) = d := by
  rw [r.flat_space ht,LinearMap.finrank_range_of_inj (r.flat_injective ht),
    Module.finrank_linearMap]
  simp

theorem cyclic_dimension (ht : r.T = LinearMap.id) [Decidable (r.character = 0)]
    [Decidable (middleSpace A.s ≤ LinearMap.range (lineLinear r.character))] :
    Module.finrank F (topSpace A.s r.T r.C) =
      (if r.character = 0 then d else d-1) +
        (if middleSpace A.s ≤ LinearMap.range (lineLinear r.character) then 0 else 1) := by
  rw [topSpace,r.cyclic_image ht,← lineLinear_rank r.character,lineLinear_range]
  split
  next h => rw [sup_eq_right.mpr h,add_zero]
  next h =>
    let E := middleSpace A.s
    let H := LinearMap.range (lineLinear r.character)
    have hlt : E ⊓ H < E := lt_of_le_of_ne inf_le_left (fun he => h (he.ge.trans inf_le_right))
    have hu := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨b,hb,hc,_,hm⟩ := r.cyclic_line ht
    have hn : Submodule.span F {lineForm r.character b} ≤ E ⊓ H :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hm,⟨b,rfl⟩⟩)
    have hl := Submodule.finrank_mono hn
    rw [finrank_span_singleton (lineForm_ne_zero _ _ hb hc)] at hl
    have hs := Submodule.finrank_sup_add_finrank_inf_eq E H
    have he : Module.finrank F E = 2 := middle_finrank A.s
    change Module.finrank F ↥(E ⊔ H) = Module.finrank F H + 1
    have hi : Module.finrank F ↥(E ⊓ H) = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (hu.trans_eq he)) hl
    rw [hi,he,add_comm 2] at hs
    exact Nat.add_right_cancel (hs.trans (Nat.add_assoc _ 1 1).symm)

theorem flat_7211 {A : Datum 7 2 1} (r : Next A 1) (ht : r.T = 0) :
    Nat.card (Fibre A.s r.T r.C) = 2097152 := by
  rw [fibre_card,coeffs_seven,r.flat_dimension ht]
  decide +kernel

theorem cyclic_7211 {A : Datum 7 2 1} (r : Next A 1) (ht : r.T = LinearMap.id) :
    Nat.card (Fibre A.s r.T r.C) = 1048576 ∨ Nat.card (Fibre A.s r.T r.C) = 2097152 ∨
      Nat.card (Fibre A.s r.T r.C) = 4194304 := by
  classical
  rw [fibre_card,coeffs_seven,r.cyclic_dimension ht]
  split_ifs <;> decide +kernel

end Gruppen2048.Binary.Fourth.Next
