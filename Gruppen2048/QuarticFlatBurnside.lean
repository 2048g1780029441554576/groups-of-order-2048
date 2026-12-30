module

public import Gruppen2048.QuarticFlatFixed

/-! Reduction of the orbit count for the flat data to two certified
lists of conjugacy classes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

variable {n : ℕ}

theorem points_conj {g g' : BasisChange n} {h h' : BasisChange 2}
    (hg : IsConj g g') (hh : IsConj h h') : points g h = points g' h' := by
  obtain ⟨u,hu⟩ := isConj_iff.mp hg
  obtain ⟨v,hv⟩ := isConj_iff.mp hh
  let s : Changes n 2 := (u,v)
  have he : (g',h') = s * (g,h) * s⁻¹ := (Prod.ext hu hv).symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm s) ?_
  intro x
  change (g,h) • x = x ↔ (g',h') • (s • x) = s • x
  rw [he,mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.toPerm s).injective.eq_iff.symm

noncomputable def weighted (xs : List (BasisChange n × ℕ)) (ys : List (BasisChange 2 × ℕ)) :=
  (xs.map (fun x => (ys.map (fun y => x.2 * y.2 * points x.1 y.1)).sum)).sum

theorem weighted_eq {xs : List (BasisChange n × ℕ)} {ys : List (BasisChange 2 × ℕ)}
    (hx : ClassList xs) (hy : ClassList ys) :
    weighted xs ys = Nat.card (Orbits n) * (frames n n * frames 2 2) := by
  classical
  let := bases n
  let := bases 2
  let := Fintype.ofFinite (Point n)
  let := Fintype.ofFinite (Orbits n)
  have hl (g g' : BasisChange n) (hg : IsConj g g') :
      (∑ h : BasisChange 2, points g h) = ∑ h : BasisChange 2, points g' h :=
    Finset.sum_congr rfl fun h _ => points_conj hg (IsConj.refl h)
  have he : (∑ g : BasisChange n, ∑ h : BasisChange 2, points g h) = weighted xs ys := by
    rw [hx.sum_eq _ hl,weighted]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [hy.sum_eq (points x.1) (fun _ _ => points_conj (IsConj.refl x.1))]
    simp only [mul_assoc,List.sum_map_mul_left]
  rw [← he,← Fintype.sum_prod_type (fun g : Changes n 2 => points g.1 g.2),
    ← basis_count,← basis_count,← Nat.card_prod]
  simp only [points,Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Changes n 2) (Point n)

end Gruppen2048.Binary.Fourth.Flat
