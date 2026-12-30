module

public import Gruppen2048.CubicFoldExtend
public import Gruppen2048.CubicFoldJoin

/-! Eine einzige Rangbestimmung erfasst die Transformationsgleichung
und die linearen Bedingungen des Parameterraums. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V U R E : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    [AddCommGroup R] [Module F R] [AddCommGroup E] [Module F E] {k : ℕ}
    [Module.Finite F V] [Module.Finite F R]

theorem joined_rank (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E)
    (T : Submodule F (U →ₗ[F] V)) (h : (LinearMap.ker C).map q = T) :
    Module.finrank F (LinearMap.range (joined f N A x q a C)) =
    Module.finrank F (LinearMap.range (right f N A x T a)) +
    Module.finrank F (LinearMap.range C) := by
  have : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  rw [joined,prod_rank_of_finite,main_range f N A x q a C T h,side_range]

theorem piece_joined (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E)
    (T : Submodule F (U →ₗ[F] V)) (h : (LinearMap.ker C).map q = T)
    (ht : Module.finrank F (LinearMap.ker C) = Module.finrank F T) :
    piece f N A x T a =
      2 ^ ((k+1) * Module.finrank F V + Module.finrank F R -
        Module.finrank F (LinearMap.range (joined f N A x q a C))) := by
  rw [piece,joined_rank f N A x q a C T h]
  have hr := LinearMap.finrank_range_add_finrank_ker C
  rw [ht] at hr
  congr 1
  omega

end Gruppen2048.Binary.Third.Pairing.Fold
