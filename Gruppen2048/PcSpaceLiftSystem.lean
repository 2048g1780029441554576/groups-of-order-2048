module

public import Gruppen2048.PcSpaceLift
public import Gruppen2048.PcSpaceCoords

/-!
# Schnitte als Lösungen eines linearen Gleichungssystems

Ein mit den Basiswechseln verträglicher Schnitt der Projektion ist durch
seine Spalten eindeutig bestimmt. Die Schnittbedingung und die
Verträglichkeit werden zu einem inhomogenen linearen Gleichungssystem
für das Tupel der Spalten, dessen Lösungen `liftTerm` zählt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Die Schnittbedingung genügt es auf den Einheitsvektoren zu prüfen. -/
theorem section_iff_units {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (f : Columns d k) :
    (∀ x, π (f x) = x) ↔ ∀ i, π (f (unit i)) = unit i := by
  constructor
  · intro h i
    exact h (unit i)
  · intro h x
    have e : (π.comp f : Columns k k) = LinearMap.id := columns_ext fun i => h i
    have ex := LinearMap.congr_fun e x
    exact ex

/-- Beide Bedingungen an einen verträglichen Schnitt, ausgedrückt durch die Spalten. -/
theorem fixedLift_iff_units {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d)
    (b : BasisChange k) (f : Columns d k) :
    ((∀ x, π (f x) = x) ∧ f ∈ (difference g b).ker) ↔
      ((∀ i, π (f (unit i)) = unit i) ∧
        (∀ i, g (f (unit i)) = ∑ j, (b (unit i)) j • f (unit j))) :=
  and_congr (section_iff_units π f) (mem_difference_ker_iff g b f)

/-- Verträgliche Schnitte entsprechen den Spaltentupeln mit den passenden Gleichungen. -/
noncomputable def fixedLiftCoordEquiv {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (g : BasisChange d) (b : BasisChange k) :
    FixedLift π g b ≃
      {v : Fin k → Vec d // (∀ i, π (v i) = unit i) ∧
        (∀ i, g (v i) = ∑ j, (b (unit i)) j • v j)} :=
  (coordEquiv d k).subtypeEquiv fun f => fixedLift_iff_units π g b f

/-- `liftTerm` zählt die Spaltentupel, die beide Gleichungen erfüllen. -/
theorem liftTerm_coords {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d)
    (b : BasisChange k) :
    liftTerm π g b =
      Nat.card {v : Fin k → Vec d // (∀ i, π (v i) = unit i) ∧
        (∀ i, g (v i) = ∑ j, (b (unit i)) j • v j)} := by
  change Nat.card (FixedLift π g b) = _
  exact Nat.card_congr (fixedLiftCoordEquiv π g b)

/-- Das lineare System: links die Projektion der Spalten, rechts die Abweichung
von der Verträglichkeit mit den beiden Basiswechseln. -/
noncomputable def liftSystem {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d)
    (b : BasisChange k) :
    (Fin k → Vec d) →ₗ[F] ((Fin k → Vec k) × (Fin k → Vec d)) where
  toFun v := ((fun i => π (v i)), (fun i => g (v i) - ∑ j, (b (unit i)) j • v j))
  map_add' v w := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change π (v i + w i) = π (v i) + π (w i)
      exact map_add π (v i) (w i)
    · change g (v i + w i) - ∑ j, (b (unit i)) j • (v j + w j) =
        (g (v i) - ∑ j, (b (unit i)) j • v j) + (g (w i) - ∑ j, (b (unit i)) j • w j)
      rw [map_add g (v i) (w i)]
      simp only [smul_add, Finset.sum_add_distrib]
      exact add_sub_add_comm _ _ _ _
  map_smul' c v := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change π (c • v i) = c • π (v i)
      exact map_smul π c (v i)
    · change g (c • v i) - ∑ j, (b (unit i)) j • (c • v j) =
        c • (g (v i) - ∑ j, (b (unit i)) j • v j)
      have e : ∑ j, (b (unit i)) j • (c • v j) = c • ∑ j, (b (unit i)) j • v j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, mul_comm]
      rw [map_smul g c (v i), e, smul_sub]

/-- Die erste Komponente des Systems ist die Projektion der jeweiligen Spalte. -/
theorem liftSystem_fst {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d)
    (b : BasisChange k) (v : Fin k → Vec d) (i : Fin k) :
    (liftSystem π g b v).1 i = π (v i) := rfl

/-- Die zweite Komponente des Systems ist die Abweichung von der Verträglichkeit. -/
theorem liftSystem_snd {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d)
    (b : BasisChange k) (v : Fin k → Vec d) (i : Fin k) :
    (liftSystem π g b v).2 i = g (v i) - ∑ j, (b (unit i)) j • v j := rfl

/-- Die Lösungen des inhomogenen Systems sind genau die Spaltentupel
verträglicher Schnitte. -/
theorem liftSystem_eq_iff {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d)
    (b : BasisChange k) (v : Fin k → Vec d) :
    liftSystem π g b v = ((unit, 0) : (Fin k → Vec k) × (Fin k → Vec d)) ↔
      ((∀ i, π (v i) = unit i) ∧
        (∀ i, g (v i) = ∑ j, (b (unit i)) j • v j)) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have e := congrFun (congrArg Prod.fst h) i
      exact e
    · have e := congrFun (congrArg Prod.snd h) i
      change g (v i) - ∑ j, (b (unit i)) j • v j = 0 at e
      exact sub_eq_zero.mp e
  · rintro ⟨h₁, h₂⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact h₁ i
    · have e : g (v i) - ∑ j, (b (unit i)) j • v j = 0 := sub_eq_zero.mpr (h₂ i)
      exact e

/-- `liftTerm` ist die Anzahl der Lösungen des inhomogenen linearen Systems. -/
theorem liftTerm_system {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d)
    (b : BasisChange k) :
    liftTerm π g b =
      Nat.card {v : Fin k → Vec d //
        liftSystem π g b v = ((unit, 0) : (Fin k → Vec k) × (Fin k → Vec d))} :=
  (liftTerm_coords π g b).trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun v => (liftSystem_eq_iff π g b v).symm))

end Gruppen2048.Binary.Space
