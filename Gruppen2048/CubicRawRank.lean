module

public import Gruppen2048.CubicFilterRank
public import Gruppen2048.CubicFilterDual
public import Gruppen2048.CubicFilterComap
public import Gruppen2048.CubicFilterLift
public import Gruppen2048.CubicRawDim

/-! Die Exponenten der Zweierpotenzen lassen sich aus einem einzigen
Spaltenrang im ursprünglichen Vektorraum bestimmen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k r : ℕ}

noncomputable def rawSpace (f : V →ₗ[F] V) (I N : Submodule F V) (A : First k)
    (B : Vec r →ₗ[F] Vec k) (x : Vec k) :=
  slack I N k r ⊔ LinearMap.range (raw f A B x)

variable [Module.Finite F V]

theorem raw_exp (f : V →ₗ[F] V) (I N : Submodule F V) (hi : Stable f I)
    (h : I ≤ N) (A : First k) (B : Vec r →ₗ[F] Vec k) (x : Vec k) :
    let H := common (induced f I hi) A (LinearMap.range B)
    let Y := descended I N.dualAnnihilator
    Module.finrank F H + Module.finrank F (zeros H Y x) =
      (k+1) * Module.finrank F V + r * Module.finrank F I -
        Module.finrank F (rawSpace f I N A B x) := by
  dsimp only
  have : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  have : Module.Finite F (Vec r →ₗ[F] V) := lift_finite_hom
  have a := comap_dim (raw f A B x) (slack I N k r)
  rw [raw_comap f I N hi h A B x,lifted_dim,Module.finrank_linearMap,finrank_vec_frames] at a
  rw [← rawSpace,slack,prod_dim,prod_dim,component_dim,component_dim] at a
  have hn := Submodule.finrank_le N
  rw [descended_ann,filtered_dim,dim_difference I N h,Nat.add_mul,one_mul]
  omega

theorem weight_rank (f : V →ₗ[F] V) (I N : Submodule F V) (hi : Stable f I)
    (h : I ≤ N) (A : First k) (B : Vec r →ₗ[F] Vec k) :
    weight f I hi N.dualAnnihilator A (LinearMap.range B) =
      (∑ x : Vec k, 2^((k+1) * Module.finrank F V + r * Module.finrank F I -
        Module.finrank F (rawSpace f I N A B x))) / 2^k := by
  unfold weight moment
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← pow_add,raw_exp f I N hi h A B x]

end Gruppen2048.Binary.Third.Pairing
