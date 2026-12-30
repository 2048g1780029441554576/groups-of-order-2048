module

public import Gruppen2048.CubicFilter
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dimensionsformel für die gefilterten Lösungsräume.

Für einen Raum `H` linearer Abbildungen, einen Unterraum `N` des Zielraums und
einen Vektor `x` vergleichen wir die Dimension von `filtered H N x` mit der
Dimension der Nullstellen `zeros H N.dualAnnihilator x`. Die Auswertung an `x`
hat auf `H` und auf `filtered H N x` denselben Kern, und ihr Bild auf
`filtered H N x` ist der Schnitt von `N` mit dem Bild auf `H`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-- Die Werte einer linearen Abbildung auf den Koordinatenachsen. -/
def filterRankAxis : (Vec k →ₗ[F] V) →ₗ[F] (Fin k → F → V) where
  toFun X := fun i c => X (Pi.single i c : Fin k → F)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Die Werte auf den Koordinatenachsen legen die Abbildung fest. -/
theorem filterRankAxis_injective :
    Function.Injective (filterRankAxis : (Vec k →ₗ[F] V) →ₗ[F] (Fin k → F → V)) := by
  intro X Z h
  exact LinearMap.pi_ext fun i c => congrFun (congrFun h i) c

/-- Der Raum der linearen Abbildungen ist endlichdimensional. -/
theorem filterRank_finite_hom [Module.Finite F V] :
    Module.Finite F (Vec k →ₗ[F] V) :=
  Module.Finite.of_injective filterRankAxis filterRankAxis_injective

/-- Zugehörigkeit zum gefilterten Raum. -/
theorem filterRank_mem_filtered (H : Submodule F (Vec k →ₗ[F] V))
    (N : Submodule F V) (x : Vec k) (X : Vec k →ₗ[F] V) :
    X ∈ filtered H N x ↔ X ∈ H ∧ X x ∈ N :=
  Iff.rfl

/-- Die Nullstellen im Annihilator von `N` sind der Annihilator der Summe von
`N` mit dem Bild der Auswertung. -/
theorem zeros_dualAnnihilator_eq (H : Submodule F (Vec k →ₗ[F] V))
    (N : Submodule F V) (x : Vec k) :
    zeros H N.dualAnnihilator x =
      (N ⊔ LinearMap.range (evalAt H x)).dualAnnihilator :=
  (Submodule.dualAnnihilator_sup_eq N (LinearMap.range (evalAt H x))).symm

/-- Das Bild der Auswertung auf dem gefilterten Raum ist der Schnitt von `N`
mit dem Bild der Auswertung auf `H`. -/
theorem range_evalAt_filtered (H : Submodule F (Vec k →ₗ[F] V))
    (N : Submodule F V) (x : Vec k) :
    LinearMap.range (evalAt (filtered H N x) x) =
      N ⊓ LinearMap.range (evalAt H x) := by
  ext v
  constructor
  · intro hv
    obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hv
    have hX := (filterRank_mem_filtered H N x X.1).mp X.2
    exact Submodule.mem_inf.mpr
      ⟨hX.2, LinearMap.mem_range.mpr ⟨⟨X.1, hX.1⟩, rfl⟩⟩
  · intro hv
    obtain ⟨hN, hR⟩ := Submodule.mem_inf.mp hv
    obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hR
    exact LinearMap.mem_range.mpr
      ⟨⟨X.1, (filterRank_mem_filtered H N x X.1).mpr ⟨X.2, hN⟩⟩, rfl⟩

/-- Eine Abbildung aus `H` mit Wert null an `x` liegt im gefilterten Raum. -/
theorem mem_filtered_of_mem_ker (H : Submodule F (Vec k →ₗ[F] V))
    (N : Submodule F V) (x : Vec k) (X : LinearMap.ker (evalAt H x)) :
    X.1.1 ∈ filtered H N x := by
  have h0 : X.1.1 x = 0 := LinearMap.mem_ker.mp X.2
  refine (filterRank_mem_filtered H N x X.1.1).mpr ⟨X.1.2, ?_⟩
  rw [h0]
  exact N.zero_mem

/-- Die Auswertung an `x` hat auf `filtered H N x` und auf `H` denselben Kern. -/
noncomputable def kerFilteredEquiv (H : Submodule F (Vec k →ₗ[F] V))
    (N : Submodule F V) (x : Vec k) :
    LinearMap.ker (evalAt (filtered H N x) x) ≃ₗ[F]
      LinearMap.ker (evalAt H x) where
  toFun X :=
    ⟨⟨X.1.1, ((filterRank_mem_filtered H N x X.1.1).mp X.1.2).1⟩,
      LinearMap.mem_ker.mpr
        (show X.1.1 x = 0 from LinearMap.mem_ker.mp X.2)⟩
  invFun X :=
    ⟨⟨X.1.1, mem_filtered_of_mem_ker H N x X⟩,
      LinearMap.mem_ker.mpr
        (show X.1.1 x = 0 from LinearMap.mem_ker.mp X.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rangformel für die Auswertung auf dem gefilterten Raum. -/
theorem finrank_filtered [Module.Finite F V] (H : Submodule F (Vec k →ₗ[F] V))
    (N : Submodule F V) (x : Vec k) :
    Module.finrank F ↥(N ⊓ LinearMap.range (evalAt H x)) +
        Module.finrank F (LinearMap.ker (evalAt H x)) =
      Module.finrank F (filtered H N x) := by
  have : Module.Finite F (Vec k →ₗ[F] V) := filterRank_finite_hom
  have hr : Module.finrank F (LinearMap.range (evalAt (filtered H N x) x)) +
      Module.finrank F (LinearMap.ker (evalAt (filtered H N x) x)) =
        Module.finrank F (filtered H N x) :=
    (evalAt (filtered H N x) x).finrank_range_add_finrank_ker
  have hk : Module.finrank F (LinearMap.ker (evalAt (filtered H N x) x)) =
      Module.finrank F (LinearMap.ker (evalAt H x)) :=
    (kerFilteredEquiv H N x).finrank_eq
  rw [range_evalAt_filtered H N x, hk] at hr
  exact hr

/-- Die Dimensionsformel für gefilterte Lösungsräume und Nullstellen. -/
theorem filtered_dim [Module.Finite F V] (H : Submodule F (Vec k →ₗ[F] V))
    (N : Submodule F V) (x : Vec k) :
    Module.finrank F H + Module.finrank F (zeros H N.dualAnnihilator x) =
      Module.finrank F (filtered H N x) +
        (Module.finrank F V - Module.finrank F N) := by
  have : Module.Finite F (Vec k →ₗ[F] V) := filterRank_finite_hom
  -- Rangformel für die Auswertung auf `H`.
  have hH : Module.finrank F (LinearMap.range (evalAt H x)) +
      Module.finrank F (LinearMap.ker (evalAt H x)) = Module.finrank F H :=
    (evalAt H x).finrank_range_add_finrank_ker
  -- Rangformel für die Auswertung auf dem gefilterten Raum.
  have hL := finrank_filtered H N x
  -- Dimensionsformel für Summe und Schnitt.
  have hS : Module.finrank F ↥(N ⊔ LinearMap.range (evalAt H x)) +
      Module.finrank F ↥(N ⊓ LinearMap.range (evalAt H x)) =
        Module.finrank F N + Module.finrank F (LinearMap.range (evalAt H x)) :=
    Submodule.finrank_sup_add_finrank_inf_eq N (LinearMap.range (evalAt H x))
  -- Dimensionsformel für den Annihilator der Summe.
  have hA : Module.finrank F ↥(N ⊔ LinearMap.range (evalAt H x)) +
      Module.finrank F (N ⊔ LinearMap.range (evalAt H x)).dualAnnihilator =
        Module.finrank F V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq
      (N ⊔ LinearMap.range (evalAt H x))
  -- Die Dimension von `N` ist höchstens die von `V`.
  have hN : Module.finrank F N + Module.finrank F N.dualAnnihilator =
      Module.finrank F V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq N
  rw [zeros_dualAnnihilator_eq H N x]
  omega

end Gruppen2048.Binary.Third.Pairing
