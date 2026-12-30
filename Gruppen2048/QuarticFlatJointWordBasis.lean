module

public import Gruppen2048.QuarticFlatJointList

/-! A list of independent words gives a parametrization without repetitions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence Module

variable {V : Type} [AddCommGroup V] [Module F V]
    {m n : ℕ} {A : V ≃ₗ[F] Vec m} {bs : List ℕ} {Z : Vec n →ₗ[F] V}

noncomputable def byWords (A : V ≃ₗ[F] Vec m) (n : ℕ) (bs : List ℕ) : Vec n →ₗ[F] V :=
  ∑ j : Fin n, (coordForm j).smulRight (A.symm (unpack m bs[j.val]!))

theorem byWords_cols (A : V ≃ₗ[F] Vec m) (hl : bs.length = n)
    (hb : ∀ x ∈ bs, x < 2^m) :
    Cols (LinearEquiv.refl F (Vec n)) A (byWords A n bs) bs := by
  refine ⟨hl,hb,fun i => ?_⟩
  change A (byWords A n bs (unit i)) = _
  simp [byWords,LinearMap.sum_apply,coordForm,unit]

theorem cols_inj (h : Cols (LinearEquiv.refl F (Vec n)) A Z bs)
    (hr : boundedRank m bs = n) : Function.Injective Z := by
  rw [h.span.rank] at hr
  have he := Z.finrank_range_add_finrank_ker
  rw [hr,finrank_pi,Fintype.card_fin] at he
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

def generated (bs : List ℕ) := (List.range (2^bs.length)).map (applyBits bs)

theorem generated_nodup (h : Cols (LinearEquiv.refl F (Vec n)) A Z bs)
    (hr : boundedRank m bs = n) : (generated bs).Nodup := by
  unfold generated
  rw [h.len]
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy he
  have ha (z) := h.apply (v := unpack n z) (x := z) rfl
  apply unpack_inj (List.mem_range.mp hx) (List.mem_range.mp hy)
  exact cols_inj h hr (A.injective ((ha x).trans (he ▸ (ha y).symm)))

theorem generated_mem (h : Cols (LinearEquiv.refl F (Vec n)) A Z bs)
    {x : ℕ} (hx : x ∈ generated bs) : x < 2^m ∧ ∃ v, A (Z v) = unpack m x := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨applyBits_lt h.bound _,unpack n z,h.apply (x := z) rfl⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
