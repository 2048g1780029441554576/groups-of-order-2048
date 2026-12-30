module

public import Gruppen2048.CubicYSum

/-! Die dualen Parameter werden auch zwischen verschiedenen
Basistripeln transportiert. Dadurch lässt sich die Reihenfolge der
Bahnzählung ändern. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Datum

variable {d e : ℕ} {A D J : Datum d e 1} {g k : Changes3 d e 1}

abbrev DualParam (A : Datum d e 1) :=
  {y : Coval d // ∀ U T, y (motionMap A.s A.S A.B (U,T)) = 0}

instance finiteCoval (d : ℕ) : Finite (Coval d) :=
  Finite.of_injective (fun y : Coval d => (y : (Pair d → Vec 1) → F)) DFunLike.coe_injective

theorem point_eq_zero (A : Datum d e 1) (a : Pair d → Vec 1) :
    A.point a = 0 ↔ a ∈ LinearMap.range (motionMap A.s A.S A.B) :=
  Submodule.Quotient.mk_eq_zero _

theorem Admits.map_zero_point (p : A.Admits D g) {a : Pair d → Vec 1}
    (ha : A.point a = 0) : D.point (changeColumns g.1 g.2.2 a) = 0 := by
  obtain ⟨b,hb⟩ := p.sends 0
  have hh := p.run_point (hb.add a)
  rw [zero_add,D.point_add,ha,← A.point_zero,p.run_point hb] at hh
  exact add_left_cancel ((add_zero (D.point b)).trans hh) |>.symm

def Admits.dual (p : A.Admits D g) (y : A.DualParam) : D.DualParam := by
  refine ⟨y.val.comp (changeCoeffs g.1.symm g.2.2.symm),?_⟩
  intro U T
  have hz := p.symm.map_zero_point ((D.point_eq_zero _).mpr
    (LinearMap.mem_range_self _ (U,T)))
  obtain ⟨⟨U',T'⟩,hh⟩ := (A.point_eq_zero _).mp hz
  change y.val (changeColumns (g⁻¹).1 (g⁻¹).2.2 (motionMap D.s D.S D.B (U,T))) = 0
  rw [← hh]
  exact y.property U' T'

theorem Admits.dual_apply (p : A.Admits D g) (y : A.DualParam) (a : Pair d → Vec 1) :
    (p.dual y).val (changeColumns g.1 g.2.2 a) = y.val a :=
  congrArg y.val (changeColumns_symm_left _ _ a)

theorem Admits.dual_iff (p : A.Admits D g) (y : A.DualParam) (z : D.DualParam) :
    p.dual y = z ↔ ∀ a, z.val (changeColumns g.1 g.2.2 a) = y.val a := by
  constructor
  · rintro rfl
    exact p.dual_apply y
  · intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    have hh := h (changeColumns g.1.symm g.2.2.symm b)
    rw [changeColumns_symm_right] at hh
    exact hh.symm

theorem Admits.dual_one (y : A.DualParam) : (Admits.refl A).dual y = y :=
  ((Admits.refl A).dual_iff _ _).mpr fun a => congrArg y.val (changeColumns_refl a)

theorem Admits.dual_mul (p : A.Admits D g) (q : D.Admits J k) (y : A.DualParam) :
    (p.trans q).dual y = q.dual (p.dual y) := by
  apply ((p.trans q).dual_iff _ _).mpr
  intro a
  change (q.dual (p.dual y)).val
    (changeColumns (g.1.trans k.1) (g.2.2.trans k.2.2) a) = _
  rw [changeColumns_trans,q.dual_apply,p.dual_apply]

instance dualAction (A : Datum d e 1) : MulAction A.stabilizer A.DualParam where
  smul g y := Admits.dual (show A.Admits A g.val from g.property) y
  one_smul := Admits.dual_one
  mul_smul g k y := Admits.dual_mul (show A.Admits A k.val from k.property)
    (show A.Admits A g.val from g.property) y

theorem dual_fixed_card (A : Datum d e 1) (j : A.stabilizer) :
    Nat.card (MulAction.fixedBy A.DualParam j) = Nat.card (MulAction.fixedBy A.space j) := by
  rw [A.fixed_dual]
  have p : A.Admits A j.val := j.property
  let f : MulAction.fixedBy A.DualParam j → {y : Coval d // A.DualFixed j y} :=
    fun z => ⟨z.val.val,z.val.property,(p.dual_iff _ _).mp z.property⟩
  apply Nat.card_congr
  exact Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : {y : Coval d // A.DualFixed j y} => t.val) h)),
    fun y => ⟨⟨⟨y.val,y.property.1⟩,(p.dual_iff _ _).mpr y.property.2⟩,rfl⟩⟩

abbrev DualOrbits (A : Datum d e 1) :=
  Quotient (MulAction.orbitRel A.stabilizer A.DualParam)

theorem dual_orbit_card (A : Datum d e 1) :
    Nat.card A.DualOrbits = Nat.card A.Orbits := by
  classical
  let := Fintype.ofFinite A.stabilizer
  let := Fintype.ofFinite A.DualParam
  let := Fintype.ofFinite A.DualOrbits
  have he : A.mass = Nat.card A.DualOrbits * Nat.card A.stabilizer := by
    unfold mass
    simp only [← dual_fixed_card]
    simp only [Nat.card_eq_fintype_card]
    exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A.stabilizer A.DualParam
  rw [A.orbit_card,he,Nat.mul_div_cancel _ (Nat.card_pos (α := A.stabilizer))]

end Gruppen2048.Binary.Third.Datum
