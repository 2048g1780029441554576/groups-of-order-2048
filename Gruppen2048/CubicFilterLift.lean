module

public import Gruppen2048.CubicFilter
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Liften von Lösungsräumen entlang der Quotientenabbildung `V → V ⧸ I`.
Das Nachschalten der Quotientenabbildung ist surjektiv, sein Kern hat die
Dimension `k * dim I`, und daraus folgt die Dimensionsformel für Urbilder. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-- Die lineare Abbildung mit vorgegebenen Werten auf den Einheitsvektoren. -/
noncomputable def liftCombine (v : Fin k → V) : Vec k →ₗ[F] V where
  toFun x := ∑ i, x i • v i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Der Wert von `liftCombine v` auf dem `i`-ten Einheitsvektor ist `v i`. -/
theorem liftCombine_single (v : Fin k → V) (i : Fin k) :
    liftCombine v (Pi.single i 1 : Fin k → F) = v i := by
  change ∑ j, (Pi.single i 1 : Fin k → F) j • v j = v i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Lineare Abbildungen sind durch ihre Werte auf den Einheitsvektoren bestimmt. -/
theorem lift_hom_ext {X Z : Vec k →ₗ[F] V}
    (h : ∀ i : Fin k, X (Pi.single i 1 : Fin k → F) = Z (Pi.single i 1 : Fin k → F)) :
    X = Z := by
  refine LinearMap.pi_ext fun i c => ?_
  have hc : (Pi.single i c : Fin k → F) = c • (Pi.single i 1 : Fin k → F) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hc, map_smul, map_smul, h i]

/-- Auswertung auf allen Einheitsvektoren als lineare Abbildung. -/
def liftValues : (Vec k →ₗ[F] V) →ₗ[F] (Fin k → V) where
  toFun X := fun i => X (Pi.single i 1 : Fin k → F)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Die Auswertung auf den Einheitsvektoren ist injektiv. -/
theorem liftValues_injective :
    Function.Injective (liftValues : (Vec k →ₗ[F] V) →ₗ[F] (Fin k → V)) := by
  intro X Z h
  exact lift_hom_ext fun i => congrFun h i

/-- Der Raum der linearen Abbildungen ist endlichdimensional. -/
theorem lift_finite_hom [Module.Finite F V] : Module.Finite F (Vec k →ₗ[F] V) :=
  Module.Finite.of_injective liftValues liftValues_injective

/-- Jede lineare Abbildung in den Quotienten lässt sich nach `V` liften. -/
theorem post_surj (I : Submodule F V) (k : ℕ) : Function.Surjective (post I k) := by
  intro Y
  have h : ∀ i : Fin k, ∃ v : V, I.mkQ v = Y (Pi.single i 1 : Fin k → F) :=
    fun i => I.mkQ_surjective _
  choose v hv using h
  refine ⟨liftCombine v, lift_hom_ext fun i => ?_⟩
  change I.mkQ (liftCombine v (Pi.single i 1 : Fin k → F)) = _
  rw [liftCombine_single]
  exact hv i

/-- Der Kern besteht genau aus den Abbildungen mit Werten in `I`. -/
theorem lift_mem_component (I : Submodule F V) (X : Vec k →ₗ[F] V) :
    X ∈ component I k ↔ ∀ x : Vec k, X x ∈ I := by
  constructor
  · intro h x
    have h1 : post I k X = 0 := LinearMap.mem_ker.mp h
    have h2 : I.mkQ (X x) = 0 := LinearMap.congr_fun h1 x
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  · intro h
    have h1 : post I k X = 0 := by
      refine LinearMap.ext fun x => ?_
      change I.mkQ (X x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h x
    exact LinearMap.mem_ker.mpr h1

/-- Linearkombinationen von Vektoren aus `I` liegen im Kern. -/
theorem liftCombine_mem (I : Submodule F V) (y : Fin k → I) :
    liftCombine (fun i => (y i : V)) ∈ component I k := by
  refine (lift_mem_component I _).mpr fun x => ?_
  change ∑ i, x i • (y i : V) ∈ I
  exact I.sum_mem fun i _ => I.smul_mem (x i) (y i).2

/-- Der Kern ist isomorph zum Raum der `k`-Tupel in `I`. -/
noncomputable def liftComponentEquiv (I : Submodule F V) (k : ℕ) :
    component I k ≃ₗ[F] (Fin k → I) where
  toFun X := fun i =>
    ⟨X.1 (Pi.single i 1 : Fin k → F), (lift_mem_component I X.1).mp X.2 _⟩
  invFun y := ⟨liftCombine (fun i => (y i : V)), liftCombine_mem I y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := Subtype.ext (lift_hom_ext fun i =>
    liftCombine_single (fun j => X.1 (Pi.single j 1 : Fin k → F)) i)
  right_inv y := funext fun i =>
    Subtype.ext (liftCombine_single (fun j => (y j : V)) i)

/-- Dimension des Kerns des Nachschaltens. -/
theorem component_dim [Module.Finite F V] (I : Submodule F V) (k : ℕ) :
    Module.finrank F (component I k) = k * Module.finrank F I := by
  rw [(liftComponentEquiv I k).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Der Kern liegt in jedem Urbild. -/
theorem lift_component_le (I : Submodule F V) (S : Submodule F (Vec k →ₗ[F] V ⧸ I)) :
    component I k ≤ S.comap (post I k) := by
  intro X hX
  have h1 : post I k X = 0 := LinearMap.mem_ker.mp hX
  rw [Submodule.mem_comap, h1]
  exact S.zero_mem

/-- Kern der auf das Urbild eingeschränkten Abbildung, elementweise. -/
theorem lift_mem_ker (I : Submodule F V) (S : Submodule F (Vec k →ₗ[F] V ⧸ I))
    (X : S.comap (post I k)) :
    X ∈ LinearMap.ker ((post I k).comp (S.comap (post I k)).subtype) ↔
      X.1 ∈ component I k := by
  constructor
  · intro h
    have h1 := LinearMap.mem_ker.mp h
    exact LinearMap.mem_ker.mpr h1
  · intro h
    have h1 : post I k X.1 = 0 := LinearMap.mem_ker.mp h
    exact LinearMap.mem_ker.mpr h1

/-- Der Kern der eingeschränkten Abbildung ist isomorph zum vollen Kern. -/
def liftKerEquiv (I : Submodule F V) (S : Submodule F (Vec k →ₗ[F] V ⧸ I)) :
    LinearMap.ker ((post I k).comp (S.comap (post I k)).subtype) ≃ₗ[F]
      component I k where
  toFun X := ⟨X.1.1, (lift_mem_ker I S X.1).mp X.2⟩
  invFun Y := ⟨⟨Y.1, lift_component_le I S Y.2⟩,
    (lift_mem_ker I S ⟨Y.1, lift_component_le I S Y.2⟩).mpr Y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Das Bild der eingeschränkten Abbildung ist der ursprüngliche Unterraum. -/
theorem lift_range (I : Submodule F V) (S : Submodule F (Vec k →ₗ[F] V ⧸ I)) :
    LinearMap.range ((post I k).comp (S.comap (post I k)).subtype) = S := by
  ext Y
  constructor
  · intro hY
    obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hY
    exact Submodule.mem_comap.mp X.2
  · intro hY
    obtain ⟨X, rfl⟩ := post_surj I k Y
    exact LinearMap.mem_range.mpr ⟨⟨X, Submodule.mem_comap.mpr hY⟩, rfl⟩

/-- Dimensionsformel für Urbilder unter dem Nachschalten der Quotientenabbildung. -/
theorem lifted_dim [Module.Finite F V] (I : Submodule F V)
    (S : Submodule F (Vec k →ₗ[F] V ⧸ I)) :
    Module.finrank F (S.comap (post I k)) =
      Module.finrank F S + k * Module.finrank F I := by
  have : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  have hn := LinearMap.finrank_range_add_finrank_ker
    ((post I k).comp (S.comap (post I k)).subtype)
  rw [lift_range I S, (liftKerEquiv I S).finrank_eq, component_dim I k] at hn
  exact hn.symm

end Gruppen2048.Binary.Third.Pairing
