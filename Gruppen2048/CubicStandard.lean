module

public import Gruppen2048.CubicShape
public import Mathlib.Tactic.Abel

/-! Jedes Schichtenmodell ist zum Standardmodell seiner Quadratabbildung
isomorph, und zwar verträglich mit Inklusion und Projektion. Dazu werden die
Einheitsvektoren in die abelsche Gruppe gehoben und bitweise aufsummiert. Die
Abweichung dieses Schnitts von der Additivität ist genau der Korrekturterm des
Standardmodells. Insbesondere ist ein Schichtenmodell bis auf Isomorphie durch
seine Quadratabbildung bestimmt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {e h : ℕ}

/-! ### Der bitweise Schnitt -/

/-- Übertrag bei der Addition zweier gehobener Bits. -/
theorem bitLift_split (a : M) (x y : F) :
    bitLift a x + bitLift a y = bitLift a (x + y) + bitLift (a + a) (x * y) := by
  have h2 : (1 + 1 : F) = 0 := by decide
  rcases scalar_cases x with rfl | rfl <;> rcases scalar_cases y with rfl | rfl <;>
    simp only [mul_zero, mul_one, add_zero, zero_add, h2, bitLift_zero, bitLift_one]

/-- Der Schnitt zu einer Familie `b` von Hebungen der Einheitsvektoren. -/
def unitLift (b : Fin e → M) (x : Vec e) : M :=
  ∑ i, bitLift (b i) (x i)

theorem unitLift_zero (b : Fin e → M) : unitLift b (0 : Vec e) = 0 := by
  unfold unitLift
  exact Finset.sum_eq_zero fun i _ => bitLift_zero (b i)

namespace Layers

/-- Der Schnitt liegt über der Identität. -/
theorem proj_unitLift (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) (x : Vec e) :
    L.proj (unitLift b x) = x := by
  calc
    L.proj (unitLift b x) = ∑ i, L.proj (bitLift (b i) (x i)) := by
      unfold unitLift
      exact map_sum L.proj _ _
    _ = ∑ i, x i • unit i :=
      Finset.sum_congr rfl fun i _ => by rw [L.bit_proj, hb i]
    _ = x := vec_units x

/-- Der Korrekturterm als Summe der einzelnen Überträge. -/
theorem inc_twist (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) (x y : Vec e) :
    L.inc (carrierTwist L.square x y) =
      ∑ i, bitLift (b i + b i) (x i * y i) := by
  have hu : carrierTwist L.square x y =
      ∑ i, (x i * y i) • L.square (unit i) := by
    unfold carrierTwist
    calc
      L.square (fun i => x i * y i) = L.square (∑ i, (x i * y i) • unit i) :=
        congrArg (fun w : Vec e => L.square w)
          (vec_units (fun i => x i * y i)).symm
      _ = ∑ i, (x i * y i) • L.square (unit i) := by
        simp only [map_sum, map_smul]
  rw [hu, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← L.bit_inc, ← hb i, L.dbl]

/-- Der Schnitt ist additiv bis auf den Korrekturterm des Standardmodells. -/
theorem unitLift_add (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) (x y : Vec e) :
    unitLift b x + unitLift b y =
      unitLift b (x + y) + L.inc (carrierTwist L.square x y) := by
  rw [L.inc_twist b hb x y]
  unfold unitLift
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => bitLift_split (b i) (x i) (y i)

/-! ### Die Abbildung aus dem Standardmodell -/

/-- Fortsetzung des Schnitts auf alle Fasern: `(u,a) ↦ unitLift b u + inc a`. -/
def standardMap (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) : Carrier L.square →+ M where
  toFun a := unitLift b (carrierBase a) + L.inc (carrierFibre a)
  map_zero' := by
    change unitLift b (0 : Vec e) + L.inc (0 : Vec h) = 0
    rw [unitLift_zero, map_zero, add_zero]
  map_add' x y := by
    change unitLift b (carrierBase x + carrierBase y) +
        L.inc (carrierFibre x + carrierFibre y +
          carrierTwist L.square (carrierBase x) (carrierBase y)) =
      (unitLift b (carrierBase x) + L.inc (carrierFibre x)) +
        (unitLift b (carrierBase y) + L.inc (carrierFibre y))
    have q := L.unitLift_add b hb (carrierBase x) (carrierBase y)
    rw [map_add L.inc, map_add L.inc]
    calc
      _ = (unitLift b (carrierBase x + carrierBase y) +
            L.inc (carrierTwist L.square (carrierBase x) (carrierBase y))) +
          (L.inc (carrierFibre x) + L.inc (carrierFibre y)) := by abel
      _ = (unitLift b (carrierBase x) + unitLift b (carrierBase y)) +
          (L.inc (carrierFibre x) + L.inc (carrierFibre y)) := by rw [← q]
      _ = _ := by abel

theorem standardMap_apply (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) (a : Carrier L.square) :
    L.standardMap b hb a =
      unitLift b (carrierBase a) + L.inc (carrierFibre a) := rfl

/-- Verträglichkeit mit den Projektionen. -/
theorem proj_standardMap (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) (a : Carrier L.square) :
    L.proj (L.standardMap b hb a) = carrierBase a := by
  rw [standardMap_apply, map_add, L.proj_unitLift b hb, L.proj_inc, add_zero]

/-- Verträglichkeit mit den Inklusionen. -/
theorem standardMap_inc (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) (z : Vec h) :
    L.standardMap b hb (carrierPair L.square 0 z) = L.inc z := by
  change unitLift b (0 : Vec e) + L.inc z = L.inc z
  rw [unitLift_zero, zero_add]

theorem standardMap_injective (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) :
    Function.Injective (L.standardMap b hb) := by
  intro a a' q
  have hbase : carrierBase a = carrierBase a' :=
    (L.proj_standardMap b hb a).symm.trans
      ((congrArg (fun w : M => L.proj w) q).trans (L.proj_standardMap b hb a'))
  have t : unitLift b (carrierBase a) + L.inc (carrierFibre a) =
      unitLift b (carrierBase a') + L.inc (carrierFibre a') := q
  rw [hbase] at t
  exact carrier_ext hbase (L.inj (add_left_cancel t))

theorem standardMap_surjective (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) :
    Function.Surjective (L.standardMap b hb) := by
  intro m
  -- Die Differenz zum Schnitt liegt im Kern der Projektion, also in der Faser.
  have hm : L.proj (m - unitLift b (L.proj m)) = 0 := by
    rw [map_sub, L.proj_unitLift b hb, sub_self]
  obtain ⟨z, hz⟩ := (L.exact _).mp hm
  refine ⟨carrierPair L.square (L.proj m) z, ?_⟩
  change unitLift b (L.proj m) + L.inc z = m
  rw [hz]
  abel

theorem standardMap_bijective (L : Layers M e h) (b : Fin e → M)
    (hb : ∀ i, L.proj (b i) = unit i) :
    Function.Bijective (L.standardMap b hb) :=
  ⟨L.standardMap_injective b hb, L.standardMap_surjective b hb⟩

/-! ### Der Isomorphismus mit dem Standardmodell -/

/-- Jedes Schichtenmodell ist zum Standardmodell seiner Quadratabbildung
isomorph, verträglich mit Inklusion und Projektion. -/
theorem standard_equiv (L : Layers M e h) :
    ∃ f : Carrier L.square ≃+ M,
      (∀ z, f ((standardLayers L.square).inc z) = L.inc z) ∧
      (∀ a, L.proj (f a) = (standardLayers L.square).proj a) := by
  have hex : ∀ i : Fin e, ∃ a, L.proj a = unit i := fun i => L.surj (unit i)
  choose b hb using hex
  refine ⟨AddEquiv.ofBijective (L.standardMap b hb)
    (L.standardMap_bijective b hb), ?_, ?_⟩
  · intro z
    exact L.standardMap_inc b hb z
  · intro a
    exact L.proj_standardMap b hb a

end Layers

end Gruppen2048.Binary.Third
