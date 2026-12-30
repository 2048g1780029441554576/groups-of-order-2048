module

public import Gruppen2048.QuarticFlatJointLiftCount

/-! Block triangular actions on the quotient and the radical. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}
    {g : BasisChange d} {H : BasisChange r} {K : BasisChange k}
    {S : Vec r →ₗ[F] Vec k}

noncomputable def triangle (H : BasisChange r) (S : Vec r →ₗ[F] Vec k) (K : BasisChange k) :
    (Vec r × Vec k) ≃ₗ[F] (Vec r × Vec k) :=
  (block S K).trans (H.prodCongr (LinearEquiv.refl F _))

theorem triangle_eq (H : BasisChange r) (S : Vec r →ₗ[F] Vec k) (K : BasisChange k) (z) :
    triangle H S K z = (H z.1,S z.1 + K z.2) := rfl

theorem triangular (L : (Vec r × Vec k) ≃ₗ[F] (Vec r × Vec k))
    (h : ∀ y, (L (0,y)).1 = 0) :
    ∃ H S K, L = triangle H S K := by
  let f := (LinearMap.fst F (Vec r) (Vec k)).comp L.toLinearMap
  let t := (LinearMap.snd F (Vec r) (Vec k)).comp L.toLinearMap
  let H := f.comp (LinearMap.inl F _ _)
  let S := t.comp (LinearMap.inl F _ _)
  let K := t.comp (LinearMap.inr F _ _)
  have he (z) : L z = (H z.1, S z.1 + K z.2) := by
    have hh := map_add L (z.1,0) (0,z.2)
    rw [Prod.mk_add_mk,add_zero,zero_add,Prod.mk.eta] at hh
    refine hh.trans (Prod.ext ?_ rfl)
    rw [Prod.fst_add,h,add_zero]
    rfl
  have hh : Function.Surjective H := by
    intro x
    obtain ⟨z,hz⟩ := L.surjective (x,0)
    exact ⟨z.1,congrArg Prod.fst ((he _).symm.trans hz)⟩
  have hk : Function.Injective K := by
    intro x y heq
    have hu : L (0,x) = L (0,y) := by rw [he,he]; simp only [heq]
    exact congrArg Prod.snd (L.injective hu)
  exact ⟨LinearEquiv.ofBijective H ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hh,hh⟩,
    S,LinearEquiv.ofBijective K ⟨hk,LinearMap.surjective_of_injective hk⟩,LinearEquiv.ext he⟩

noncomputable def AxisMove (g : BasisChange d) (X : Floor d r) (H : BasisChange r) :=
  ∀ v, read (axisRows X) (g v) = H (read (axisRows X) v)

noncomputable def RowMove (g : BasisChange d) (X : Floor d r) (Q : Rows d k) (S : Vec r →ₗ[F] Vec k)
    (K : BasisChange k) :=
  ∀ v, read Q (g v) = S (read (axisRows X) v) + K (read Q v)

def MarkMove (g : BasisChange d) (C : Covec d) (M : Marks d k) (K : BasisChange k) :=
  (∀ y, (M (K y)).2 = (M y).2) ∧
  ∀ v, C v = 0 → ∀ y, (M (K y)).1 (g v) = (M y).1 v

def FormMove (M : Marks d k) (q : Coeffs r) (H : BasisChange r) (S : Vec r →ₗ[F] Vec k) :=
  ∀ x, Scalar.value q (H x) + (M (S x)).2 = Scalar.value q x

def Stable (g : BasisChange d) (b : Bundle d r k) :=
  (∀ x, b.C (g x) = b.C x) ∧ ∃ H S K,
    AxisMove g b.X H ∧ RowMove g b.X b.Q S K ∧ MarkMove g b.C b.M K ∧ FormMove b.M b.q H S

end Gruppen2048.Binary.Fourth.Flat.Joint
