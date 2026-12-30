module

public import Gruppen2048.CubicWideLiftWeight
public import Mathlib.Algebra.BigOperators.Finprod

/-! A class sum for weighted invariant subspaces in every dimension.
Images of smaller dimension cancel in the consecutive difference. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Extension

open Gruppen2048.Binary.Third.Interval Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k h : ℕ}

variable (M : Submodule F (Vec h →ₗ[F] V)) (f : V →ₗ[F] V)

noncomputable def exchange (A : First k) :
    (Σ D : Vec h →ₗ[F] Vec k, ↥(solution M f A D)) ≃
      Σ X : homs f A, ↥(M.comap (postMap X.val h)) where
  toFun x := ⟨⟨x.2.val,((mem_solution M f A x.1 x.2.val).mp x.2.property).1⟩,
    x.1,((mem_solution M f A x.1 x.2.val).mp x.2.property).2⟩
  invFun x := ⟨x.2.val,x.1.val,
    (mem_solution M f A x.2.val x.1.val).mpr ⟨x.1.property,x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def action (A : First k) : ℕ :=
  ∑ᶠ D : Vec h →ₗ[F] Vec k, value M f A D

noncomputable def below (k : ℕ) : ℕ :=
  ∑ᶠ W : AtMost f k, weight M W.val

noncomputable def blockSum (xs : List (First k × ℕ)) : ℕ :=
  (xs.map fun x => x.2 * action M f x.1).sum

variable [Module.Finite F V]

theorem action_eq (A : First k) :
    action M f A = 2^(h*k) * ∑ᶠ X : homs f A, weight M (LinearMap.range X.val) := by
  classical
  let : Fintype (homs f A) := Fintype.ofFinite _
  have : Finite (Vec h →ₗ[F] Vec k) := finite_of_moduleFinite _
  have : Finite (Vec k →ₗ[F] V) := finite_of_moduleFinite _
  let : Fintype (Vec h →ₗ[F] Vec k) := Fintype.ofFinite _
  rw [action,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  have he := Nat.card_congr (exchange M f A)
  rw [Nat.card_sigma,Nat.card_sigma] at he
  simp only [← solution_count]
  rw [← Finset.sum_mul,he,Finset.sum_mul]
  simp only [postMap_count,
    Finset.mul_sum]

theorem action_conj (A B : First k) (hc : IsConj A B) : action M f A = action M f B := by
  classical
  let : Fintype (homs f A) := Fintype.ofFinite _
  let : Fintype (homs f B) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := isConj_iff.mp hc
  have hm : B * s = s * A := by rw [← hs,inv_mul_cancel_right]
  have hx : ∀ x, B (s x) = s (A x) := fun x => DFunLike.congr_fun hm x
  rw [action_eq,action_eq,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  congr 1
  refine Fintype.sum_equiv (allRepsTransport f A B s hx) _ _ fun X => ?_
  exact congrArg (weight M) (range_eq_of_reframe _ _ s.symm fun _ => rfl)

theorem weighted_images (hf : Function.Injective f) (k : ℕ) :
    (∑ᶠ u : Intertwiners f k, weight M (imageAt f k u).val) =
      below M f k * frames k k := by
  classical
  have : Finite (First k) := allReps_first_finite k
  have : Finite (Submodule F V) := finite_submodules_split
  let : Fintype (Intertwiners f k) := Fintype.ofFinite _
  let : Fintype (AtMost f k) := Fintype.ofFinite _
  rw [below,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.sum_mul,
    ← Finset.sum_fiberwise Finset.univ (imageAt f k)]
  refine Finset.sum_congr rfl fun W _ => ?_
  have hw := Nat.card_congr (image_fiber f hf W).some
  rw [basis_count,Nat.card_eq_fintype_card,Fintype.card_subtype] at hw
  rw [Finset.sum_congr rfl (g := fun _ => weight M W.val) (fun u hu => by
    rw [(Finset.mem_filter.mp hu).2]),Finset.sum_const,hw,smul_eq_mul,mul_comm]

theorem blockSum_eq (hf : Function.Injective f) {xs : List (First k × ℕ)} (hx : ClassList xs) :
    blockSum M f xs = 2^(h*k) * (below M f k * frames k k) := by
  classical
  have : Finite (First k) := allReps_first_finite k
  let : Fintype (First k) := Fintype.ofFinite _
  let : ∀ A : First k, Fintype (homs f A) := fun _ => Fintype.ofFinite _
  rw [blockSum,← hx.sum_eq (action M f) (action_conj M f),← weighted_images M f hf k,
    finsum_eq_sum_of_fintype,Fintype.sum_sigma]
  simp only [action_eq,finsum_eq_sum_of_fintype,Finset.mul_sum,imageAt]

theorem below_eq (hf : Function.Injective f) {xs : List (First k × ℕ)} (hx : ClassList xs) :
    below M f k = blockSum M f xs / (2^(h*k) * frames k k) := by
  have hp : 0 < frames k k := by
    have : Finite (First k) := allReps_first_finite k
    rw [← basis_count]
    exact Nat.card_pos
  rw [blockSum_eq M f hf hx,mul_left_comm,Nat.mul_div_cancel _ (Nat.mul_pos (by positivity) hp)]

theorem below_succ (k : ℕ) :
    below M f (k+1) = below M f k + ∑ᶠ W : Interval.Planes f (k+1), weight M W.val := by
  classical
  have : Finite (Submodule F V) := finite_submodules_split
  let : Fintype (AtMost f (k+1)) := Fintype.ofFinite _
  let : Fintype (AtMost f k) := Fintype.ofFinite _
  let : Fintype (Interval.Planes f (k+1)) := Fintype.ofFinite _
  simp only [below,finsum_eq_sum_of_fintype]
  rw [← (atMostSplit f k).sum_comp (fun W => weight M W.val),Fintype.sum_sum_type]
  rfl

theorem planes_diff (hf : Function.Injective f)
    {xs : List (First (k+1) × ℕ)} (hx : ClassList xs)
    {ys : List (First k × ℕ)} (hy : ClassList ys) :
    (∑ᶠ W : Interval.Planes f (k+1), weight M W.val) =
      blockSum M f xs / (2^(h*(k+1)) * frames (k+1) (k+1)) -
      blockSum M f ys / (2^(h*k) * frames k k) := by
  rw [← below_eq M f hf hx,← below_eq M f hf hy,below_succ,Nat.add_sub_cancel_left]

#print axioms planes_diff

end Gruppen2048.Binary.Third.Wide.Extension
