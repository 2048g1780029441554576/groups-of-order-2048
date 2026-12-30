module

public import Gruppen2048.CubicWideSum

/-! A parent symmetry has at most one lift to a given based solution
space. The contribution is independent of the basis used to compute it. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Datum

variable {d e h : ℕ} {s : Family d e} {A D : Datum d e h}
  {c : Changes3 d e h}

def parent (s : Family d e) : Subgroup (First d) where
  carrier := {P | movedSpace P (middleSpace s) = middleSpace s}
  one_mem' := movedSpace_one _
  mul_mem' {P Q} hp hq := by
    change movedSpace (P*Q) _ = _
    rw [movedSpace_mul,show movedSpace Q _ = _ from hq]
    exact hp
  inv_mem' {P} hp := by
    change movedSpace P⁻¹ _ = _
    exact (congrArg (movedSpace P⁻¹) (show movedSpace P _ = _ from hp).symm).trans
      (by rw [← movedSpace_mul,inv_mul_cancel,movedSpace_one])

instance finiteGroup (s : Family d e) : Finite (parent s) := finiteParent s s

def firstMap (A : Datum d e h) (g : A.stabilizer) : parent A.s :=
  ⟨g.val.1,(middle_match_iff _ _ _).mpr ⟨g.val.2.1,(show A.Admits A g.val from g.property).quad_eq⟩⟩

theorem first_inj (A : Datum d e h) : Function.Injective (firstMap A) := by
  rintro ⟨⟨P,Q,Z⟩,hp⟩ ⟨⟨P',Q',Z'⟩,hq⟩ he
  have hP : P = P' := congrArg Subtype.val he
  subst P'
  change A.Admits A (P,Q,Z) at hp
  change A.Admits A (P,Q',Z') at hq
  have hQ := middle_match_unique A.s A.s P Q Q' hp.quad_eq hq.quad_eq
  subst Q'
  have hZ : Z = Z' := by
    apply LinearEquiv.toLinearMap_injective
    exact solve_values_ext A.full
      (fun w => (hp.square_eq w).trans (hq.square_eq w).symm)
      (fun x w => (hp.action_eq x w).trans (hq.action_eq x w).symm)
  subst Z'
  rfl

open scoped Classical in
noncomputable def score (A : Datum d e h) (P : First d) : ℕ :=
  if hg : ∃ g : A.stabilizer, g.val.1 = P then A.term hg.choose else 0

theorem score_eq (A : Datum d e h) (g : A.stabilizer) : score A g.val.1 = A.term g := by
  have hg : ∃ k : A.stabilizer, k.val.1 = g.val.1 := ⟨g,rfl⟩
  rw [score,dite_eq_left hg,first_inj A (show firstMap A hg.choose = firstMap A g from
    Subtype.ext hg.choose_spec)]

theorem score_zero (A : Datum d e h) (P : First d) (hp : ¬ ∃ g : A.stabilizer, g.val.1 = P) :
    score A P = 0 := by rw [score,dite_eq_right hp]

theorem sum_score (A : Datum d e h) [Fintype (parent A.s)] :
    (∑ P : parent A.s, score A P.val) = A.linearMass := by
  classical
  let := Fintype.ofFinite A.stabilizer
  let f : A.stabilizer ↪ parent A.s := ⟨firstMap A,first_inj A⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) ?_,Finset.sum_map,linearMass]
  · exact Finset.sum_congr rfl fun g _ => score_eq _ g
  · intro P _ hn
    refine score_zero A P.val ?_
    rintro ⟨g,hg⟩
    exact hn (Finset.mem_map.mpr ⟨g,Finset.mem_univ _,Subtype.ext hg⟩)

noncomputable def runEquiv (p : A.Admits D c) : A.space ≃ D.space where
  toFun := p.run
  invFun := p.symm.run
  left_inv x := by
    rw [← p.run_mul p.symm]
    generalize_proofs hp
    simp only [inv_mul_cancel]
    exact Admits.run_one _ _
  right_inv x := by
    rw [← p.symm.run_mul p]
    generalize_proofs hp
    simp only [mul_inv_cancel]
    exact Admits.run_one _ _

def transport (p : A.Admits D c) (g : A.stabilizer) : D.stabilizer :=
  ⟨c * g.val * c⁻¹, p.symm.trans ((show A.Admits A g.val from g.property).trans p)⟩

theorem term_transport (p : A.Admits D c) (g : A.stabilizer) :
    A.term g = D.term (transport p g) := by
  rw [← fixed_pow,← fixed_pow]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (runEquiv p) ?_
  intro x
  have q : A.Admits A g.val := g.property
  change q.run x = x ↔ (p.symm.trans (q.trans p)).run (p.run x) = p.run x
  rw [p.symm.run_mul (q.trans p),q.run_mul p,show p.symm.run (p.run x) = x from (runEquiv p).left_inv x]
  exact (runEquiv p).injective.eq_iff.symm

theorem score_transport (p : A.Admits D c) (P : First d) :
    score A P = score D (c.1 * P * c.1⁻¹) := by
  by_cases hp : ∃ g : A.stabilizer, g.val.1 = P
  · obtain ⟨g,rfl⟩ := hp
    exact (score_eq A g).trans ((term_transport p g).trans (score_eq D (transport p g)).symm)
  · rw [score_zero _ _ hp]
    symm
    refine score_zero _ _ ?_
    rintro ⟨g,hg⟩
    refine hp ⟨transport p.symm g,?_⟩
    change c.1⁻¹ * g.val.1 * (c.1⁻¹)⁻¹ = P
    rw [hg,inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]

noncomputable def ofPair (p : SolvePairs s h) : Datum d e h :=
  ⟨s,p.val.1,p.val.2,p.property.1,p.property.2⟩

theorem score_pair (U : Planes s h) (p : SolvePairs s h) (hp : solveRange p = U.val)
    (P : First d) : score (datum U) P = score (ofPair p) P := by
  obtain ⟨Z,hS,hB⟩ := (solveRange_eq_iff (pair U) p).mp ((pair_range U).trans hp.symm)
  have hc : (datum U).Admits (ofPair p) (1,1,Z) := ⟨fun _ => rfl,hS,hB⟩
  simpa only [one_mul,inv_one,mul_one] using score_transport hc P

#print axioms score_pair
#print axioms sum_score

end Gruppen2048.Binary.Third.Wide
