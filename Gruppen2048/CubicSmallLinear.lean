module

public import Gruppen2048.CubicSmallIdentity
public import Gruppen2048.CubicWideAverage

/-! Linear maps certified by columns in a fixed binary coordinate system. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide

variable {V : Type} [AddCommGroup V] [Module F V] {n t m d e : ℕ}

noncomputable def combine (C : V ≃ₗ[F] Vec n) (xs : Fin t → ℕ) : Vec t →ₗ[F] V :=
  liftCombine fun i => C.symm (unpack n (xs i))

theorem combine_unit (C : V ≃ₗ[F] Vec n) (xs : Fin t → ℕ) (j : Fin t) :
    combine C xs (unit j) = C.symm (unpack n (xs j)) := by
  rw [combine, Interval.unit_single_id, liftCombine_single]

theorem combine_word (C : V ≃ₗ[F] Vec n) (xs : Fin t → ℕ) (x : ℕ) :
    combine C xs (unpack t x) = C.symm (unpack n (applyBits (List.ofFn xs) x)) := by
  rw [unpack_applyBits (n := t) (List.length_ofFn), map_sum]
  simp only [combine, liftCombine, map_smul, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]

theorem combine_rank (C : V ≃ₗ[F] Vec n) (xs : Fin t → ℕ) :
    Module.finrank F (LinearMap.range (combine C xs)) = boundedRank n (List.ofFn xs) := by
  have he : LinearMap.range (combine C xs) = Submodule.span F (vectors C (List.ofFn xs)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change (∑ i, x i • C.symm (unpack n (xs i))) ∈ _
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨xs i, List.mem_ofFn.mpr ⟨i,rfl⟩, C.apply_symm_apply _⟩)
    · apply Submodule.span_le.mpr
      rintro x ⟨v,hv,hx⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact ⟨unit i, by rw [combine_unit, ← hx, C.symm_apply_apply]⟩
  rw [he, vectors_rank C]

variable {ps : Places} {s : Family d e} {rs : List ℕ}

noncomputable def quotient (hp : GoodPlaces d n ps) (xs : Fin n → ℕ) (m : ℕ) :
    Coeffs d →ₗ[F] Vec m :=
  (combine (LinearEquiv.refl F (Vec m)) xs).comp (coeffCodec hp).toLinearMap

theorem quotient_apply (hp : GoodPlaces d n ps) (xs : Fin n → ℕ) (c : Coeffs d) (w : ℕ)
    (hc : coeffCodec hp c = unpack n w) :
    quotient hp xs m c = unpack m (applyBits (List.ofFn xs) w) := by
  rw [quotient, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hc, combine_word]
  rfl

theorem quotient_ok (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs) (xs : Fin n → ℕ)
    (hd : n = e + m) (hk : ∀ r ∈ rs, applyBits (List.ofFn xs) r = 0)
    (hx : boundedRank m (List.ofFn xs) = m) :
    Function.Surjective (quotient hp xs m) ∧ LinearMap.ker (quotient hp xs m) = middleSpace s := by
  have hm : middleSpace s ≤ LinearMap.ker (quotient hp xs m) := by
    rw [rows_middle hp hr, Submodule.span_le]
    rintro c ⟨r,h,hc⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, quotient_apply hp xs c r hc, hk r h, unpack_zero]
  have hq : Module.finrank F (LinearMap.range (quotient hp xs m)) = m := by
    rw [quotient, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, combine_rank, hx]
  have hs : Module.finrank F (middleSpace s) = e := by
    rw [middleSpace, LinearMap.finrank_range_of_inj (middle_injective s),
      Module.finrank_linearMap]
    simp
  have hh := (quotient hp xs m).finrank_range_add_finrank_ker
  rw [hq, (coeffCodec hp).finrank_eq, Interval.finrank_vec_frames] at hh
  exact ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (hq.trans (Interval.finrank_vec_frames m).symm)),
    (Submodule.eq_of_le_of_finrank_eq hm (hs.trans (Nat.add_left_cancel
      (hh.trans (hd.trans (add_comm _ _)))).symm)).symm⟩

#print axioms quotient_ok

end Gruppen2048.Binary.Third.Small
