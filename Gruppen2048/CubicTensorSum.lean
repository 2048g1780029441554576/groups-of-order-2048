module

public import Gruppen2048.CubicPairingWeight
public import Gruppen2048.CubicPairingAllowed

/-! Der Tensor ist der einzige verbleibende Index innerhalb der
Fixpunktzahl. Über die dualen Funktionale wird nicht mehr iteriert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic

open Gruppen2048.Binary.Third.Interval Pairing

variable {d e : ℕ} {P : First d}

structure TensorKey (P : First d) (e : ℕ) where
  t : TensorFn d
  ht : tensorMove P t = t
  quad : tensorIn t ⊤
  law : tensorLaw t
  nonzero : tensorSpan t ≠ ⊥
  small : Module.finrank F (tensorRows t) ≤ e

namespace TensorKey

variable (u : TensorKey P e)

abbrev Y := allowed P u.t

def pair (y : u.Y) : Index P e :=
  let hy := (mem_allowed _ _ _).mp y.property
  ⟨y.val,u.t,hy.1,u.ht,u.quad,u.law,u.nonzero,hy.2.1,hy.2.2,u.small⟩

def equiv (P : First d) (e : ℕ) : Index P e ≃ Σ u : TensorKey P e, u.Y where
  toFun i :=
    ⟨⟨i.t,i.ht,i.quad,i.law,i.nonzero,i.small⟩,
      ⟨i.y,(mem_allowed _ _ _).mpr ⟨i.hy,i.flag,i.le⟩⟩⟩
  invFun v := v.1.pair v.2
  left_inv _ := rfl
  right_inv _ := rfl

instance finite (P : First d) (e : ℕ) : Finite (TensorKey P e) := by
  apply Finite.of_injective (fun u : TensorKey P e => u.pair 0)
  rintro ⟨t,_,_,_,_,_⟩ ⟨s,_,_,_,_,_⟩ h
  have he : t = s := congrArg Index.t h
  subst s
  rfl

noncomputable def gap := e - Module.finrank F (tensorRows u.t)

theorem gap_lt : u.gap < e := (u.pair 0).gap_lt

noncomputable def value : ℕ :=
  if u.gap = 0 then 2 ^ Module.finrank F u.Y
  else combined (changeCoeffs P 1) (tensorRows u.t) (u.pair 0).lower u.Y
    (smallReps u.gap) / frames u.gap u.gap

theorem value_eq [Fintype u.Y] (he : e ≤ 6) :
    (∑ y : u.Y, Nat.card (u.pair y).Spaces) = u.value := by
  unfold value
  by_cases hz : u.gap = 0
  · rw [ite_eq_left hz]
    have h (y : u.Y) : Nat.card (u.pair y).Spaces = 1 := (u.pair y).gap_zero hz
    simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    rw [← Nat.card_eq_fintype_card]
    exact card_eq_two_pow_finrank u.Y
  · rw [ite_eq_right hz]
    have hk : u.gap ≤ 5 := by have := u.gap_lt; omega
    exact combined_card (changeCoeffs P 1) (changeColumnsEquiv P 1).injective
      (tensorRows u.t) (u.pair 0).lower u.Y (fun y => (u.pair y).le)
      (fun y => (u.pair y).upper) e u.small (smallReps_ok hz hk)

end TensorKey

noncomputable def tensorSum (e : ℕ) (P : First d) :=
  let := Fintype.ofFinite (TensorKey P e)
  ∑ u : TensorKey P e, u.value

theorem contribution_tensor (e : ℕ) (P : First d) (he : e ≤ 6) :
    contribution e P = tensorSum e P := by
  classical
  let := Fintype.ofFinite (Index P e)
  let := Fintype.ofFinite (TensorKey P e)
  let : ∀ u : TensorKey P e, Fintype u.Y := fun _ => Fintype.ofFinite _
  rw [contribution_sum]
  unfold indexSum tensorSum
  rw [← Equiv.sum_comp (TensorKey.equiv P e).symm,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun u _ => u.value_eq he

noncomputable def tensorFormula (e : ℕ) (xs : List (First d × ℕ)) :=
  (xs.map (fun x => x.2 * tensorSum e x.1)).sum / frames d d

theorem profile_tensor (hs : d+e+1 = 11) (hd : 4 ≤ d) (he : 0 < e)
    {xs : List (First d × ℕ)} (hx : ClassList xs) :
    profileCount [d,e,1] = tensorFormula e xs := by
  rw [profile_weighted hs (by omega) he hx]
  unfold weighted tensorFormula
  simp only [fun P : First d => contribution_tensor e P (by omega)]

theorem tensor641 :
    profileCount [6,4,1] = tensorFormula 4 (representatives 6 matrices6 weights6) :=
  profile_tensor (by decide) (by decide) (by decide) reps6

end Gruppen2048.Binary.Third.Intrinsic
