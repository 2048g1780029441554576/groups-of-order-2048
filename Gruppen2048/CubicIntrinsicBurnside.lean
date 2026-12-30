module

public import Gruppen2048.CubicIntrinsic
public import Gruppen2048.Conjugacy

/-! Die bereits zertifizierten Konjugationsklassen der ersten Schicht
genügen für die Zählung mit eindimensionaler letzter Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic

variable {d e : ℕ}

instance finite (d e : ℕ) : Finite (Intrinsic d e) :=
  Finite.of_surjective _ DualLabel.forget_onto

noncomputable def contribution (e : ℕ) (P : First d) : ℕ :=
  Nat.card (MulAction.fixedBy (Intrinsic d e) P)

theorem contribution_conj (e : ℕ) (P Q : First d) (h : IsConj P Q) :
    contribution e P = contribution e Q := by
  obtain ⟨s,rfl⟩ := isConj_iff.mp h
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm s) ?_
  intro v
  change P • v = v ↔ (s * P * s⁻¹) • (s • v) = s • v
  rw [mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.toPerm s).injective.eq_iff.symm

noncomputable def weighted (e : ℕ) (xs : List (First d × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * contribution e x.1)).sum

theorem weighted_eq (e : ℕ) {xs : List (First d × ℕ)} (hx : ClassList xs) :
    weighted e xs = Nat.card (Types d e) * frames d d := by
  classical
  let := bases d
  let := Fintype.ofFinite (Intrinsic d e)
  let := Fintype.ofFinite (Types d e)
  rw [weighted,← hx.sum_eq _ (contribution_conj e),← basis_count]
  simp only [contribution,Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (First d) (Intrinsic d e)

theorem profile_weighted (hs : d+e+1 = 11) (hd : 0 < d) (he : 0 < e)
    {xs : List (First d × ℕ)} (hx : ClassList xs) :
    profileCount [d,e,1] = weighted e xs / frames d d := by
  have pos : 0 < frames d d := by
    let := finite_basis d
    rw [← basis_count]
    exact Nat.card_pos
  rw [DualLabel.profile_intrinsic hs hd he,weighted_eq e hx,Nat.mul_div_cancel _ pos]

end Gruppen2048.Binary.Third.Intrinsic
