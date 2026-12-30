module

public import Gruppen2048.CubicWideWeights

/-! The sum over solution spaces is constant on conjugacy classes in
the parent stabilizer. The weights can be checked by centralizer bounds. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e h : ℕ} {s : Family d e}

def Pulls (P : parent s) (V U : Planes s h) : Prop :=
  ∃ g : Arrows (datum U) (datum V), g.val.1 = P.val

theorem pulls_unique (P : parent s) (V : Planes s h) : ∃! U, Pulls P V U := by
  obtain ⟨⟨U,g⟩,hg⟩ := (parentMap_bijective s (datum V)).surjective P
  refine ⟨U,⟨g,congrArg Subtype.val hg⟩,?_⟩
  rintro W ⟨k,hk⟩
  exact congrArg Sigma.fst ((parentMap_bijective s (datum V)).injective
    (show parentMap s (datum V) ⟨W,k⟩ = parentMap s (datum V) ⟨U,g⟩ from
      (Subtype.ext hk).trans hg.symm))

theorem Pulls.symm {P : parent s} {V U : Planes s h} (hp : Pulls P V U) :
    Pulls P⁻¹ U V := by
  obtain ⟨g,hg⟩ := hp
  exact ⟨⟨g.val⁻¹,g.property.symm⟩,congrArg Inv.inv hg⟩

noncomputable def pull (P : parent s) (V : Planes s h) : Planes s h :=
  (pulls_unique P V).exists.choose

theorem pulls (P : parent s) (V : Planes s h) : Pulls P V (pull P V) :=
  (pulls_unique P V).exists.choose_spec

theorem inv_pull (P : parent s) (V : Planes s h) : pull P⁻¹ (pull P V) = V :=
  (pulls_unique P⁻¹ _).unique (pulls _ _) (pulls P V).symm

noncomputable def pullEquiv (P : parent s) (h : ℕ) : Equiv.Perm (Planes s h) where
  toFun := pull P
  invFun := pull P⁻¹
  left_inv := inv_pull P
  right_inv V := by simpa only [inv_inv] using inv_pull P⁻¹ V

theorem pull_ne_zero {P : parent s} {U : Planes s h} (hu : pull P U ≠ U) :
    score (datum U) P.val = 0 := by
  refine score_zero _ _ ?_
  rintro ⟨g,hg⟩
  exact hu ((pulls_unique P U).unique (pulls _ _) ⟨⟨g.val,g.property⟩,hg⟩)

noncomputable def parentScore (h : ℕ) (P : parent s) : ℕ :=
  let := Fintype.ofFinite (Planes s h)
  ∑ U : Planes s h, score (datum U) P.val

theorem parentScore_conj (h : ℕ) (P Q : parent s) (hc : IsConj P Q) :
    parentScore h P = parentScore h Q := by
  obtain ⟨T,rfl⟩ := isConj_iff.mp hc
  let := Fintype.ofFinite (Planes s h)
  unfold parentScore
  rw [← Equiv.sum_comp (pullEquiv T h) (fun U => score (datum U) P.val)]
  refine Finset.sum_congr rfl fun U _ => ?_
  obtain ⟨g,hg⟩ := pulls T U
  have he := score_transport g.property P.val
  rw [hg] at he
  exact he

theorem parentMass_scores (s : Family d e) (h : ℕ) [fp : Fintype (parent s)] :
    parentMass s h = ∑ P : parent s, parentScore h P := by
  let := Fintype.ofFinite (Planes s h)
  unfold parentMass parentScore
  rw [Finset.sum_comm (f := fun P U => score (datum U) (P : parent s).val)]
  exact Finset.sum_congr rfl fun U _ => (@sum_score _ _ _ (datum U) fp).symm

variable {I : Type} [Fintype I] {G : Type} [Group G]

structure Classes (r : I → G) (w : I → ℕ) : Prop where
  separated : ∀ i j, IsConj (r i) (r j) → i = j
  bound : ∀ i, w i * Nat.card (Subgroup.centralizer {r i}) ≤ Nat.card G
  total : ∑ i, w i = Nat.card G

theorem Classes.sum_eq [Fintype G] {r : I → G} {w : I → ℕ} (hc : Classes r w)
    (f : G → ℕ) (hf : ∀ x y, IsConj x y → f x = f y) :
    (∑ g, f g) = ∑ i, w i * f (r i) := by
  classical
  let C (i : I) := (Set.toFinite (conjugatesOf (r i))).toFinset
  have hm (i : I) (g : G) : g ∈ C i ↔ IsConj (r i) g := Set.Finite.mem_toFinset _
  have hd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint C := by
    intro i _ j _ hn
    exact Finset.disjoint_left.mpr fun g hi hj =>
      hn (hc.separated i j (((hm i g).mp hi).trans ((hm j g).mp hj).symm))
  have hl (i : I) (_ : i ∈ Finset.univ) : w i ≤ (C i).card := by
    have he : (C i).card = (conjugatesOf (r i)).ncard := (Set.ncard_eq_toFinset_card _).symm
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := Subgroup.centralizer {r i}))
    rw [he,← Subgroup.index_centralizer_eq_ncard,Subgroup.index_mul_card]
    exact hc.bound i
  have he : (∑ i, w i) = ∑ i, (C i).card := by
    refine le_antisymm (Finset.sum_le_sum hl) ?_
    rw [← Finset.card_biUnion hd,hc.total,Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hu : Finset.univ.biUnion C = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hd,← he,hc.total,Nat.card_eq_fintype_card]
  rw [← hu,Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.sum_eq_sum_iff_of_le hl).mp he i hi,
    Finset.sum_eq_card_nsmul (b := f (r i)) (fun g hg => (hf _ _ ((hm i g).mp hg)).symm),
    smul_eq_mul]

theorem parentTotal_classes {r : I → parent s} {w : I → ℕ} (hc : Classes r w) (h : ℕ) :
    parentTotal s h = (∑ i, w i * parentScore h (r i)) / (∑ i, w i) := by
  let := Fintype.ofFinite (parent s)
  rw [parentTotal,parentMass_scores,hc.sum_eq _ (parentScore_conj h),hc.total]
  rfl

#print axioms parentScore_conj
#print axioms parentTotal_classes

end Gruppen2048.Binary.Third.Wide
