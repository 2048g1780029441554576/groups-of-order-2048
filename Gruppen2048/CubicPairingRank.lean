module

public import Gruppen2048.CubicPairing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Rangformel für die Testabbildung einer Paarung. Das Bild von `test H y`
liegt im Dualraum von `Vec k`; sein Annihilator im Bidualraum entspricht
unter der Auswertungsabbildung genau den gemeinsamen Nullstellen aller
Funktionale `x ↦ y (X x)` mit `X` in `H`. Daraus folgt eine Zählformel, die
den Kern der Testabbildung mit diesen Nullstellen verbindet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

/-- Die Mächtigkeit eines endlichdimensionalen Raumes als Zweierpotenz. -/
theorem natCard_two_pow (W : Type) [AddCommGroup W] [Module F W] [Module.Finite F W] :
    Nat.card W = 2 ^ Module.finrank F W := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-- Eine lineare Abbildung, gegeben durch ihre Werte auf den Koordinatenachsen. -/
def axisValues : (Vec k →ₗ[F] V) →ₗ[F] (Fin k → F → V) where
  toFun X := fun i c => X (Pi.single i c : Fin k → F)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Die Werte auf den Koordinatenachsen bestimmen die Abbildung. -/
theorem axisValues_injective :
    Function.Injective (axisValues : (Vec k →ₗ[F] V) →ₗ[F] (Fin k → F → V)) := by
  intro X Z h
  exact LinearMap.pi_ext fun i c => congrFun (congrFun h i) c

/-- Der Raum der linearen Abbildungen in einen endlichdimensionalen Raum
ist endlichdimensional. -/
theorem finite_hom [Module.Finite F V] : Module.Finite F (Vec k →ₗ[F] V) :=
  Module.Finite.of_injective axisValues axisValues_injective

/-- Der Dualraum des Koordinatenraumes hat dieselbe Dimension. -/
theorem finrank_covec : Module.finrank F (Covec k) = k := by
  exact Subspace.dual_finrank_eq.trans (Module.finrank_fin_fun F)

/-- Die Auswertung an `x` annulliert das Bild der Testabbildung genau dann,
wenn `x` eine gemeinsame Nullstelle ist. -/
theorem eval_mem_annihilator_iff (H : Submodule F (Vec k →ₗ[F] V))
    (y : Module.Dual F V) (x : Vec k) :
    Module.evalEquiv F (Vec k) x ∈ (LinearMap.range (test H y)).dualAnnihilator ↔
      ∀ X : H, y (X.val x) = 0 := by
  have hev : ∀ l : Module.Dual F (Vec k), Module.evalEquiv F (Vec k) x l = l x :=
    fun _ => rfl
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hx X
    have h : Module.evalEquiv F (Vec k) x (test H y X) = 0 :=
      hx _ (LinearMap.mem_range_self (test H y) X)
    exact (hev (test H y X)).symm.trans h
  · rintro hx _ ⟨X, rfl⟩
    exact (hev (test H y X)).trans (hx X)

/-- Die gemeinsamen Nullstellen entsprechen dem Annihilator des Bildes. -/
noncomputable def commonZerosEquiv (H : Submodule F (Vec k →ₗ[F] V))
    (y : Module.Dual F V) :
    {x : Vec k // ∀ X : H, y (X.val x) = 0} ≃
      (LinearMap.range (test H y)).dualAnnihilator :=
  (Module.evalEquiv F (Vec k)).toEquiv.subtypeEquiv
    fun x => (eval_mem_annihilator_iff H y x).symm

/-- Die Anzahl der gemeinsamen Nullstellen als Zweierpotenz. -/
theorem card_commonZeros (H : Submodule F (Vec k →ₗ[F] V)) (y : Module.Dual F V) :
    Nat.card {x : Vec k // ∀ X : H, y (X.val x) = 0} =
      2 ^ Module.finrank F (LinearMap.range (test H y)).dualAnnihilator :=
  (Nat.card_congr (commonZerosEquiv H y)).trans (natCard_two_pow (LinearMap.range (test H y)).dualAnnihilator)

/-- Die Rangformel auf der Ebene der Dimensionen. -/
theorem finrank_ker_test [Module.Finite F V] (H : Submodule F (Vec k →ₗ[F] V))
    (y : Module.Dual F V) :
    Module.finrank F (LinearMap.ker (test H y)) + k =
      Module.finrank F H +
        Module.finrank F (LinearMap.range (test H y)).dualAnnihilator := by
  have : Module.Finite F (Vec k →ₗ[F] V) := finite_hom
  -- Dimensionsformel für die Testabbildung.
  have hr : Module.finrank F (LinearMap.range (test H y)) +
      Module.finrank F (LinearMap.ker (test H y)) = Module.finrank F H :=
    (test H y).finrank_range_add_finrank_ker
  -- Dimensionsformel für den Annihilator des Bildes.
  have ha : Module.finrank F (LinearMap.range (test H y)) +
      Module.finrank F (LinearMap.range (test H y)).dualAnnihilator = k :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq
      (LinearMap.range (test H y))).trans finrank_covec
  omega

/-- Der Kern der Testabbildung und die gemeinsamen Nullstellen bestimmen
sich gegenseitig über die Mächtigkeit von `H`. -/
theorem test_rank [Module.Finite F V] (H : Submodule F (Vec k →ₗ[F] V))
    (y : Module.Dual F V) :
    Nat.card (LinearMap.ker (test H y)) * 2^k =
      Nat.card H * Nat.card {x : Vec k // ∀ X : H, y (X.val x) = 0} := by
  have : Module.Finite F (Vec k →ₗ[F] V) := finite_hom
  have h1 : Nat.card (LinearMap.ker (test H y)) =
      2 ^ Module.finrank F (LinearMap.ker (test H y)) := natCard_two_pow (LinearMap.ker (test H y))
  have h2 : Nat.card H = 2 ^ Module.finrank F H := natCard_two_pow H
  rw [h1, h2, card_commonZeros H y, ← pow_add, ← pow_add, finrank_ker_test H y]

end Gruppen2048.Binary.Third.Pairing
