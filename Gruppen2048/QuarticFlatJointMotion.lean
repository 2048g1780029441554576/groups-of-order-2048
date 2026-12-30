module

public import Gruppen2048.QuarticFlatJointTrimCount
public import Gruppen2048.QuarticFlatJointPlane
public import Gruppen2048.ChainManyPlan

/-! Certifying centralizing changes and the pivot of a nonzero character. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

open Gruppen2048.Chain.Many

def central (n : ℕ) (as bs : List ℕ) := decide (GoodMatrix n bs) && commutes n as bs

theorem central_ok (ha : Encodes (Code.dual K) as) {bs} (h : central k as bs = true) :
    ∃ B : BasisChange k, Encodes (Code.dual B) bs ∧ ∀ x, K (B x) = B (K x) := by
  rw [central,Bool.and_eq_true,decide_eq_true_iff] at h
  have hb := encodes_dual (Code.dual_columns (decode_encodes h.1))
  refine ⟨_,hb,?_⟩
  let B := (Code.contra k).symm (decode k bs)
  have he : K * B = B * K := by
    apply (Code.contra k).injective
    rw [map_mul,map_mul]
    exact commutes_ok ha hb h.2
  exact fun x => DFunLike.congr_fun he x

theorem dual_ok (ha : Encodes (Code.dual K) as) : DualColumns K as := by
  have he := Code.dual_columns ha
  change DualColumns ((Code.contra k).symm ((Code.contra k) K)) as at he
  rwa [MulEquiv.symm_apply_apply] at he

theorem character_ok (hp : DualColumns P gs) (C : Covec d) :
    applyBits gs (covecCode C) = covecCode C ↔ ∀ x, C (P x) = C x := by
  have hu : unpack d (covecCode C) = Code.coordinates d C := funext (covec_unpack C)
  have he := dual_act hp hu
  constructor
  · intro h x
    rw [h,hu] at he
    have hh := LinearMap.congr_fun ((Code.coordinates d).injective he) (P x)
    change C (P x) = C (P.symm (P x)) at hh
    rwa [P.symm_apply_apply] at hh
  intro h
  apply unpack_inj (applyBits_lt hp.2.1 _) (covec_bound _)
  rw [he,hu,pull_char h]

theorem pivot_ok {p : ℕ} (h : (covecCode C).testBit p = true) :
    ∃ i : Fin d, i.val = p ∧ C (unit i) = 1 := by
  have hp : p < d := by
    by_contra! hle
    have hb := Nat.testBit_lt_two_pow ((covec_bound C).trans_le (Nat.pow_le_pow_right (by decide +kernel) hle))
    rw [h] at hb
    contradiction
  refine ⟨⟨p,hp⟩,rfl,?_⟩
  rw [← covec_unpack]
  change (if (covecCode C).testBit p then (1 : F) else 0) = 1
  rw [ite_eq_left h]

end Gruppen2048.Binary.Fourth.Flat.Joint
