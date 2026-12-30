module

public import Gruppen2048.QuarticFlatQuotient
public import Gruppen2048.Conjugacy

/-! Burnside formula over the top space for arbitrary dimensions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third

variable {d e : ℕ} {x y z : Code d e} {g h : BasisChange d}

noncomputable def points (e : ℕ) (g : BasisChange d) := Nat.card (MulAction.fixedBy (Sheets d e) g)

theorem points_conj (e : ℕ) (g h : BasisChange d) (he : IsConj g h) :
    points e g = points e h := by
  obtain ⟨k,rfl⟩ := isConj_iff.mp he
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm k) ?_
  intro u
  change g • u = u ↔ (k * g * k⁻¹) • (k • u) = k • u
  rw [mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.toPerm k).injective.eq_iff.symm

noncomputable def weighted (e : ℕ) (xs : List (BasisChange d × ℕ)) :=
  (xs.map (fun x => x.2 * points e x.1)).sum

theorem weighted_eq (e : ℕ) {xs : List (BasisChange d × ℕ)} (hx : ClassList xs) :
    weighted e xs = Nat.card (Classes d e) * frames d d := by
  classical
  let := bases d
  let := Fintype.ofFinite (Sheets d e)
  let := Fintype.ofFinite (Orbits d e)
  rw [weighted,← hx.sum_eq _ (points_conj e),← basis_count,card_orbits]
  simp only [points,Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (BasisChange d) (Sheets d e)

theorem target_eq (hs : d+e+1+1 = 11) (hd : 0 < d) (he : 0 < e)
    {xs : List (BasisChange d × ℕ)} (hx : ClassList xs) :
    Nat.card (Target d e) = weighted e xs / frames d d := by
  have hp : 0 < frames d d := by
    let := finite_basis d
    rw [← basis_count]
    exact Nat.card_pos
  rw [target hs hd he,weighted_eq e hx,Nat.mul_div_cancel _ hp]

theorem fixed_iff (x : Code d e) (g : BasisChange d) :
    g • sheet x = sheet x ↔ Over x x g := move_iff

end Gruppen2048.Binary.Fourth.Flat.Code
