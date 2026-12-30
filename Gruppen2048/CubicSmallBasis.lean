module

public import Gruppen2048.CubicSmallCoordinates

/-! A bit certificate for an entire identity contribution. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Packed

variable {d e h t n m : ℕ} {ps : Places} {s : Family d e} {rs : List ℕ}

theorem basis_in_subspace {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {u : ℕ} (C : V ≃ₗ[F] Vec u) (S : Submodule F V) (xs : Fin t → ℕ)
    (ht : Module.finrank F S = t) (hx : boundedRank u (List.ofFn xs) = t)
    (hk : ∀ a, C.symm (unpack _ (xs a)) ∈ S) :
    ∃ B : Vec t ≃ₗ[F] S, ∀ a, (B (unit a)).val = C.symm (unpack _ (xs a)) := by
  let f := Small.combine C xs
  have hf : LinearMap.range f ≤ S := by
    rintro _ ⟨x, rfl⟩
    change (∑ i, x i • C.symm (unpack u (xs i))) ∈ _
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hk i)
  have he : LinearMap.range f = S :=
    Submodule.eq_of_le_of_finrank_eq hf ((combine_rank C xs).trans (hx.trans ht.symm))
  let g := f.codRestrict S (fun x => hf (LinearMap.mem_range_self f x))
  have hg : Function.Bijective g := by
    have : Finite V := Module.finite_of_finite F
    apply (Nat.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro y
      obtain ⟨x, h⟩ := show y.val ∈ LinearMap.range f from he.symm ▸ y.property
      exact ⟨x, Subtype.ext h⟩
    · conv_rhs => rw [Module.natCard_eq_pow_finrank (K := F)]
      rw [Module.natCard_eq_pow_finrank (K := F), ht, Interval.finrank_vec_frames]
  exact ⟨LinearEquiv.ofBijective g hg, fun a => combine_unit C xs a⟩

set_option maxHeartbeats 600000 in
theorem scalar_basis (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs) (xs : Fin t → ℕ)
    (ht : solveDim d (solveTable d ps) rs = t)
    (hx : boundedRank ((d+1)*e) (List.ofFn xs) = t)
    (hk : ∀ a, applyBits (compatibility d e ps rs) (xs a) = 0) :
    ∃ C : Vec t ≃ₗ[F] solveSpace s, ∀ a,
      (C (unit a)).val = (scalarCodec d e).symm (unpack _ (xs a)) := by
  have hm (a : Fin t) : (scalarCodec d e).symm (unpack _ (xs a)) ∈ solveSpace s := by
    rw [← solveAll_ker, LinearMap.mem_ker, solve_eval hp hr, hk, unpack_zero]
  exact basis_in_subspace (V := Scalars d e) (scalarCodec d e) (solveSpace s) xs
    ((solve_finrank_dim hp hr).trans ht) hx hm

def shearTable (d e : ℕ) (ps : Places) (π : Fin n → ℕ) (xs : Fin t → ℕ) :
    Fin d → Fin e → Fin t → ℕ :=
  fun i k a => applyBits (shearCols ps π i k) (xs a)

structure Data (n t : ℕ) where
  rows : List ℕ
  projection : Fin n → ℕ
  basis : Fin t → ℕ

namespace Data

variable (D : Data n t)

def Valid (d e m : ℕ) (ps : Places) : Prop :=
  GoodRows e n D.rows ∧ n = e + m ∧
  (∀ r ∈ D.rows, applyBits (List.ofFn D.projection) r = 0) ∧
  boundedRank m (List.ofFn D.projection) = m ∧
  solveDim d (solveTable d ps) D.rows = t ∧
  boundedRank ((d+1)*e) (List.ofFn D.basis) = t ∧
  (∀ a, applyBits (compatibility d e ps D.rows) (D.basis a) = 0) ∧
  (∀ i k a, shearTable d e ps D.projection D.basis i k a < 2^m)

instance (d e m : ℕ) (ps : Places) : Decidable (D.Valid d e m ps) := by
  unfold Valid
  infer_instance

def value (d e m w : ℕ) (ps : Places) (L : List (Shape h t)) :=
  batch w (size (L.map Shape.chart)) (m*h) (charts w m t (L.map Shape.chart))
    (columns (shearTable d e ps D.projection D.basis))

theorem value_eq {w : ℕ} (hp : GoodPlaces d n ps) (hv : D.Valid d e m ps)
    (hr : SolveRows hp s D.rows) (L : List (Shape h t)) (hn : (L.map Shape.p).Nodup)
    (hh : h ≤ t) (hc : size (L.map Shape.chart) = frames t h / frames h h)
    (hm : m*h ≤ w) (hl : d*e ≤ w)
    (hb : size (L.map Shape.chart) * 2^(d*e) < base w - 1) :
    D.value d e m w ps L = parentScore h (1 : parent s) := by
  obtain ⟨_,hd,hk,hx,ht,hi,hb',hy⟩ := hv
  obtain ⟨C,hC⟩ := scalar_basis hp hr D.basis ht hi hb'
  obtain ⟨hs,hπ⟩ := quotient_ok hp hr D.projection hd hk hx
  let ys := shearTable d e ps D.projection D.basis
  have hys : Shears C (quotient hp D.projection m) ys := by
    intro i k a
    refine ⟨hy i k a, ?_⟩
    rw [hC, shear_eval]
    rfl
  have he : (columns ys).length = d*e := by
    simp [columns, List.length_flatten, List.sum_ofFn]
  exact (identity_sum C _ ys hys hs hπ L hn hh hc hm (he.trans_le hl) (by rw [he]; exact hb)).symm

#print axioms value_eq

end Data

end Gruppen2048.Binary.Third.Small
