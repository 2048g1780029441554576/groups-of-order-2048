module

public import Gruppen2048.PcSpaceLift

/-!
# Fasern linearer Abbildungen über dem Körper mit zwei Elementen

Die Faser einer linearen Abbildung `L` über `w` ist leer oder eine
Nebenklasse des Kerns. Ihre Mächtigkeit lässt sich ohne Fallunterscheidung
durch die Kerne von `L` und der um die Spalte `w` erweiterten Abbildung
`(v, t) ↦ L v + t • w` ausdrücken.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]

/-! ## Vorbereitungen -/

/-- Jeder Skalar ist null oder eins. -/
theorem fiber_scalar (t : F) : t = 0 ∨ t = 1 := by
  revert t
  decide

/-- In einem Raum über `F` ist jeder Vektor zu sich selbst invers. -/
theorem fiber_double (w : W) : w + w = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  calc
    w + w = ((1 : F) + 1) • w := by rw [add_smul, one_smul]
    _ = 0 := by rw [h, zero_smul]

/-- Ein endlicher Raum ist endlich erzeugt. -/
theorem fiber_finite [Finite V] : Module.Finite F V :=
  ⟨⟨(Set.toFinite (Set.univ : Set V)).toFinset, by simp⟩⟩

/-- Die Mächtigkeit des Kerns ist eine Zweierpotenz. -/
theorem fiber_card_ker [Finite V] (L : V →ₗ[F] W) :
    Nat.card (LinearMap.ker L) = 2 ^ Module.finrank F (LinearMap.ker L) := by
  haveI : Module.Finite F (LinearMap.ker L) := fiber_finite
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]

/-- Die Dimension des Kerns, ausgedrückt durch den Rang. -/
theorem fiber_finrank_ker [Finite V] (L : V →ₗ[F] W) :
    Module.finrank F (LinearMap.ker L) =
      Module.finrank F V - Module.finrank F (LinearMap.range L) := by
  haveI : Module.Finite F V := fiber_finite
  have h := LinearMap.finrank_range_add_finrank_ker L
  omega

/-! ## Die Faser als Nebenklasse des Kerns -/

/-- Verschiebung um `v₀` identifiziert die Faser durch `v₀` mit dem Kern. -/
noncomputable def liftFiberEquivKer (L : V →ₗ[F] W) (v₀ : V) :
    {v : V // L v = L v₀} ≃ LinearMap.ker L where
  toFun v := ⟨v.val - v₀, by
    rw [LinearMap.mem_ker, map_sub, v.property, sub_self]⟩
  invFun u := ⟨u.val + v₀, by
    rw [map_add, LinearMap.mem_ker.mp u.property, zero_add]⟩
  left_inv v := Subtype.ext (sub_add_cancel v.val v₀)
  right_inv u := Subtype.ext (add_sub_cancel_right u.val v₀)

open Classical in
/-- Die Faser über `w` ist leer oder so groß wie der Kern. -/
theorem lift_fiber [Finite V] (L : V →ₗ[F] W) (w : W) :
    Nat.card {v : V // L v = w} =
      if w ∈ LinearMap.range L then 2 ^ Module.finrank F (LinearMap.ker L) else 0 := by
  by_cases h : w ∈ LinearMap.range L
  · rw [if_pos h]
    obtain ⟨v₀, rfl⟩ := LinearMap.mem_range.mp h
    rw [Nat.card_congr (liftFiberEquivKer L v₀), fiber_card_ker L]
  · rw [if_neg h]
    haveI : IsEmpty {v : V // L v = w} :=
      ⟨fun v => h (LinearMap.mem_range.mpr ⟨v.val, v.property⟩)⟩
    exact Nat.card_of_isEmpty

/-! ## Erweiterung um eine Spalte -/

/-- Die um die Spalte `w` erweiterte Abbildung `(v, t) ↦ L v + t • w`. -/
noncomputable def liftEnlarged (L : V →ₗ[F] W) (w : W) : (V × F) →ₗ[F] W where
  toFun p := L p.1 + p.2 • w
  map_add' p q := by
    change L (p.1 + q.1) + (p.2 + q.2) • w = (L p.1 + p.2 • w) + (L q.1 + q.2 • w)
    rw [map_add, add_smul]
    exact add_add_add_comm _ _ _ _
  map_smul' c p := by
    change L (c • p.1) + (c * p.2) • w = c • (L p.1 + p.2 • w)
    rw [map_smul, mul_smul, smul_add]

theorem liftEnlarged_apply (L : V →ₗ[F] W) (w : W) (v : V) (t : F) :
    liftEnlarged L w (v, t) = L v + t • w := rfl

/-- Kernelemente mit letzter Koordinate null sind Kernelemente von `L`. -/
theorem liftEnlarged_mem_zero (L : V →ₗ[F] W) (w : W) (v : V) :
    (v, (0 : F)) ∈ LinearMap.ker (liftEnlarged L w) ↔ L v = 0 := by
  rw [LinearMap.mem_ker, liftEnlarged_apply, zero_smul, add_zero]

/-- Kernelemente mit letzter Koordinate eins sind Urbilder von `w`. -/
theorem liftEnlarged_mem_one (L : V →ₗ[F] W) (w : W) (v : V) :
    (v, (1 : F)) ∈ LinearMap.ker (liftEnlarged L w) ↔ L v = w := by
  rw [LinearMap.mem_ker, liftEnlarged_apply, one_smul]
  constructor
  · intro h
    calc
      L v = L v + (w + w) := by rw [fiber_double w, add_zero]
      _ = (L v + w) + w := (add_assoc _ _ _).symm
      _ = w := by rw [h, zero_add]
  · intro h
    rw [h]
    exact fiber_double w

/-- Kern und Faser zusammen bilden in den erweiterten Kern ab. -/
noncomputable def liftSumMap (L : V →ₗ[F] W) (w : W) :
    (↥(LinearMap.ker L)) ⊕ {v : V // L v = w} → ↥(LinearMap.ker (liftEnlarged L w))
  | Sum.inl u =>
      ⟨(u.val, 0), (liftEnlarged_mem_zero L w u.val).mpr (LinearMap.mem_ker.mp u.property)⟩
  | Sum.inr v =>
      ⟨(v.val, 1), (liftEnlarged_mem_one L w v.val).mpr v.property⟩

/-- Die letzte Koordinate trennt die beiden Summanden. -/
theorem liftSumMap_bijective (L : V →ₗ[F] W) (w : W) :
    Function.Bijective (liftSumMap L w) := by
  constructor
  · rintro (u | v) (u' | v') h
    · have h₁ := congrArg (fun z : ↥(LinearMap.ker (liftEnlarged L w)) => z.val.1) h
      exact congrArg Sum.inl (Subtype.ext h₁)
    · have h₂ := congrArg (fun z : ↥(LinearMap.ker (liftEnlarged L w)) => z.val.2) h
      exact absurd (show (0 : F) = 1 from h₂) (by decide)
    · have h₂ := congrArg (fun z : ↥(LinearMap.ker (liftEnlarged L w)) => z.val.2) h
      exact absurd (show (1 : F) = 0 from h₂) (by decide)
    · have h₁ := congrArg (fun z : ↥(LinearMap.ker (liftEnlarged L w)) => z.val.1) h
      exact congrArg Sum.inr (Subtype.ext h₁)
  · rintro ⟨⟨v, t⟩, h⟩
    rcases fiber_scalar t with rfl | rfl
    · exact ⟨Sum.inl ⟨v, LinearMap.mem_ker.mpr ((liftEnlarged_mem_zero L w v).mp h)⟩, rfl⟩
    · exact ⟨Sum.inr ⟨v, (liftEnlarged_mem_one L w v).mp h⟩, rfl⟩

/-- Der erweiterte Kern ist die disjunkte Vereinigung von Kern und Faser. -/
noncomputable def liftSumEquiv (L : V →ₗ[F] W) (w : W) :
    (↥(LinearMap.ker L)) ⊕ {v : V // L v = w} ≃ ↥(LinearMap.ker (liftEnlarged L w)) :=
  Equiv.ofBijective (liftSumMap L w) (liftSumMap_bijective L w)

/-- Additive Form der Zählung. -/
theorem liftEnlarged_card_ker [Finite V] (L : V →ₗ[F] W) (w : W) :
    Nat.card (LinearMap.ker (liftEnlarged L w)) =
      Nat.card (LinearMap.ker L) + Nat.card {v : V // L v = w} := by
  rw [← Nat.card_congr (liftSumEquiv L w), Nat.card_sum]

/-- Die Faser als Differenz der Mächtigkeiten des erweiterten und des
ursprünglichen Kerns. -/
theorem lift_add_column [Finite V] (L : V →ₗ[F] W) (w : W) :
    Nat.card {v : V // L v = w} =
      2 ^ Module.finrank F (LinearMap.ker (liftEnlarged L w)) -
        2 ^ Module.finrank F (LinearMap.ker L) := by
  have h := liftEnlarged_card_ker L w
  rw [fiber_card_ker (liftEnlarged L w), fiber_card_ker L] at h
  rw [h, Nat.add_sub_cancel_left]

/-- Dieselbe Zählung, ausgedrückt durch die Ränge der beiden Abbildungen. -/
theorem lift_add_column_rank [Finite V] (L : V →ₗ[F] W) (w : W) :
    Nat.card {v : V // L v = w} =
      2 ^ (Module.finrank F V + 1 -
          Module.finrank F (LinearMap.range (liftEnlarged L w))) -
        2 ^ (Module.finrank F V - Module.finrank F (LinearMap.range L)) := by
  haveI : Module.Finite F V := fiber_finite
  rw [lift_add_column L w, fiber_finrank_ker (liftEnlarged L w), fiber_finrank_ker L,
    Module.finrank_prod, Module.finrank_self]

end Gruppen2048.Binary.Space
