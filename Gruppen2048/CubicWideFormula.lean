module

public import Gruppen2048.CubicWideAction
public import Gruppen2048.CubicReps

/-! Burnside over the first and last layers. Each stable tensor family and
middle space contributes the rank term with its affine obstruction. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e h : ℕ} {g : Changes d h}

abbrev Stable (g : Changes d h) (e : ℕ) := MulAction.fixedBy (Base d e h) g

noncomputable def middle (a : Stable g e) : First e :=
  ((transition _ _ g).mp a.property).choose

noncomputable def lift (a : Stable g e) : a.val.rep.stabilizer :=
  ⟨(g.1,middle a,g.2),((transition _ _ g).mp a.property).choose_spec⟩

theorem fixed_iff (a : Stable g e) (u : a.val.rep.space) :
    g • (⟨a.val,u⟩ : Sheet d e h) = ⟨a.val,u⟩ ↔ lift a • u = u := by
  rw [smul_iff]
  constructor
  · rintro ⟨Q,hp,he⟩
    have heq : Q = middle a := unique hp (lift a).property
    subst Q
    exact he
  · exact fun he => ⟨middle a,(lift a).property,he⟩

noncomputable def fixedEquiv (g : Changes d h) (e : ℕ) :
    MulAction.fixedBy (Sheet d e h) g ≃
      Σ a : Stable g e, MulAction.fixedBy a.val.rep.space (lift a) where
  toFun x := by
    let a : Stable g e := ⟨x.val.1,(smul_base g x.val).symm.trans (congrArg Sigma.fst x.property)⟩
    exact ⟨a,x.val.2,(fixed_iff a _).mp x.property⟩
  invFun x := ⟨⟨x.1.val,x.2.val⟩,(fixed_iff x.1 _).mpr x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def contribution (e : ℕ) (g : Changes d h) : ℕ :=
  let := Fintype.ofFinite (Stable g e)
  ∑ a : Stable g e, a.val.rep.term (lift a)

theorem contribution_eq (e : ℕ) (g : Changes d h) :
    contribution e g = Nat.card (MulAction.fixedBy (Sheet d e h) g) := by
  classical
  let := Fintype.ofFinite (Stable g e)
  let : ∀ a : Stable g e, Fintype (MulAction.fixedBy a.val.rep.space (lift a)) :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_congr (fixedEquiv g e)]
  unfold contribution
  simp only [← Datum.fixed_pow,Nat.card_eq_fintype_card,Fintype.card_sigma]

theorem contribution_conj (e : ℕ) {P P' : First d} {Z Z' : First h}
    (hp : IsConj P P') (hz : IsConj Z Z') :
    contribution e (P,Z) = contribution e (P',Z') := by
  rw [contribution_eq,contribution_eq]
  obtain ⟨s,rfl⟩ := isConj_iff.mp hp
  obtain ⟨t,rfl⟩ := isConj_iff.mp hz
  let u := (s,t)
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm u) ?_
  intro x
  change (P,Z) • x = x ↔ (u * (P,Z) * u⁻¹) • (u • x) = u • x
  rw [mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.toPerm u).injective.eq_iff.symm

noncomputable def weighted (e : ℕ) (xs : List (First d × ℕ)) (ys : List (First h × ℕ)) : ℕ :=
  (xs.map fun x => (ys.map fun y => x.2 * y.2 * contribution e (x.1,y.1)).sum).sum

theorem weighted_eq (e : ℕ) {xs : List (First d × ℕ)} {ys : List (First h × ℕ)}
    (hx : ClassList xs) (hy : ClassList ys) :
    weighted e xs ys = Nat.card (Types d e h) * (frames d d * frames h h) := by
  classical
  let := bases d
  let := bases h
  let := Fintype.ofFinite (Sheet d e h)
  let := Fintype.ofFinite (Types d e h)
  have he : weighted e xs ys = ∑ g : Changes d h, contribution e g := by
    have hp (P P' : First d) (hc : IsConj P P') :
        (∑ Z : First h, contribution e (P,Z)) = ∑ Z : First h, contribution e (P',Z) :=
      Finset.sum_congr rfl fun Z _ => contribution_conj e hc (IsConj.refl Z)
    rw [Fintype.sum_prod_type,hx.sum_eq _ hp,weighted]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [hy.sum_eq (fun Z => contribution e (x.1,Z))
      (fun _ _ => contribution_conj e (IsConj.refl x.1))]
    simp only [mul_assoc,List.sum_map_mul_left]
  rw [he,← basis_count,← basis_count,← Nat.card_prod]
  simp only [contribution_eq,Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Changes d h) (Sheet d e h)

theorem profile_formula (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    {xs : List (First d × ℕ)} {ys : List (First h × ℕ)} (hx : ClassList xs) (hy : ClassList ys) :
    profileCount [d,e,h] = weighted e xs ys / (frames d d * frames h h) := by
  have pos (j : ℕ) : 0 < frames j j := by
    let := finite_basis j
    rw [← basis_count]
    exact Nat.card_pos
  rw [profile_types hs hd he hh,weighted_eq e hx hy,Nat.mul_div_cancel _ (Nat.mul_pos (pos _) (pos _))]

theorem reduction722 : profileCount [7,2,2] =
    weighted 2 (representatives 7 matrices7 weights7) (representatives 2 matrices2 weights2) /
      (frames 7 7 * frames 2 2) :=
  profile_formula (by decide) (by decide) (by decide) (by decide) reps7 reps2

theorem reduction632 : profileCount [6,3,2] =
    weighted 3 (representatives 6 matrices6 weights6) (representatives 2 matrices2 weights2) /
      (frames 6 6 * frames 2 2) :=
  profile_formula (by decide) (by decide) (by decide) (by decide) reps6 reps2

theorem reduction623 : profileCount [6,2,3] =
    weighted 2 (representatives 6 matrices6 weights6) (representatives 3 matrices3 weights3) /
      (frames 6 6 * frames 3 3) :=
  profile_formula (by decide) (by decide) (by decide) (by decide) reps6 reps3

theorem reduction542 : profileCount [5,4,2] =
    weighted 4 (representatives 5 matrices5 weights5) (representatives 2 matrices2 weights2) /
      (frames 5 5 * frames 2 2) :=
  profile_formula (by decide) (by decide) (by decide) (by decide) reps5 reps2

theorem reduction533 : profileCount [5,3,3] =
    weighted 3 (representatives 5 matrices5 weights5) (representatives 3 matrices3 weights3) /
      (frames 5 5 * frames 3 3) :=
  profile_formula (by decide) (by decide) (by decide) (by decide) reps5 reps3

theorem reduction452 : profileCount [4,5,2] =
    weighted 5 (representatives 4 matrices4 weights4) (representatives 2 matrices2 weights2) /
      (frames 4 4 * frames 2 2) :=
  profile_formula (by decide) (by decide) (by decide) (by decide) reps4 reps2

theorem reduction443 : profileCount [4,4,3] =
    weighted 4 (representatives 4 matrices4 weights4) (representatives 3 matrices3 weights3) /
      (frames 4 4 * frames 3 3) :=
  profile_formula (by decide) (by decide) (by decide) (by decide) reps4 reps3

#print axioms profile_formula
#print axioms reduction722

end Gruppen2048.Binary.Third.Wide
