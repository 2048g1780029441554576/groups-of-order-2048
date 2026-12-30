module

public import Gruppen2048.CubicFoldSystem
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Koordinaten auf dem Quotienten des Dualraums

Eine Basis `B : Vec i ≃ₗ[F] L` des Trägers `L` liefert Koordinaten auf dem
Quotienten `Source L`: Die Klasse einer Linearform `u` wird durch die Werte
von `u` auf den Basisvektoren `B (unit j)` beschrieben. Diese Zuordnung ist
ein linearer Isomorphismus auf `Vec i`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d i : ℕ} {L : Submodule F (Target d)}

/-- Jeder Vektor ist die Summe seiner skalierten Einheitsvektoren. -/
theorem sample_vec_sum (w : Vec i) : w = ∑ j : Fin i, w j • unit j := by
  refine funext fun l => ?_
  -- Außerhalb des Index `l` verschwinden alle Summanden.
  have h0 : ∀ j : Fin i, j ≠ l → (w j • unit j : Vec i) l = 0 := by
    intro j hj
    change w j * (if j = l then (1 : F) else 0) = 0
    rw [if_neg hj, mul_zero]
  -- Der Summand zum Index `l` liefert genau den Eintrag.
  have h1 : (w l • unit l : Vec i) l = w l := by
    change w l * (if l = l then (1 : F) else 0) = w l
    rw [if_pos rfl, mul_one]
  have hs : ∑ j : Fin i, (w j • unit j : Vec i) l = w l :=
    (Fintype.sum_eq_single l h0).trans h1
  rw [Finset.sum_apply]
  exact hs.symm

/-- Eine Linearform ist durch ihre Werte auf den Einheitsvektoren
bestimmt. -/
theorem sample_form_sum (f : Vec i →ₗ[F] F) (w : Vec i) :
    f w = ∑ j : Fin i, w j * f (unit j) :=
  calc
    f w = f (∑ j : Fin i, w j • unit j) := congrArg f (sample_vec_sum w)
    _ = ∑ j : Fin i, f (w j • unit j) := map_sum f _ _
    _ = ∑ j : Fin i, w j * f (unit j) :=
      Finset.sum_congr rfl fun j _ =>
        (map_smul f (w j) (unit j)).trans (smul_eq_mul _ _)

/-- Die Auswertung einer Linearform auf den Basisvektoren von `L`. -/
noncomputable def sampleForms (B : Vec i ≃ₗ[F] L) :
    Module.Dual F (Target d) →ₗ[F] Vec i where
  toFun u := fun j => u (B (unit j)).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Die Werte auf der Basis bestimmen die Linearform auf ganz `L`. -/
theorem sampleForms_value (B : Vec i ≃ₗ[F] L) (u : Module.Dual F (Target d))
    (w : Vec i) :
    u (B w).val = ∑ j : Fin i, w j * sampleForms B u j :=
  sample_form_sum (LinearMap.comp u (L.subtype.comp B.toLinearMap)) w

/-- Formen aus dem Annihilator von `L` haben verschwindende Koordinaten. -/
theorem annihilator_le_sampleForms (B : Vec i ≃ₗ[F] L) :
    L.dualAnnihilator ≤ LinearMap.ker (sampleForms B) := by
  intro u hu
  rw [Submodule.mem_dualAnnihilator] at hu
  exact LinearMap.mem_ker.mpr
    (funext fun j => hu (B (unit j)).val (B (unit j)).property)

/-- Die induzierte Koordinatenabbildung auf dem Quotienten. -/
noncomputable def sampleMap (B : Vec i ≃ₗ[F] L) : Source L →ₗ[F] Vec i :=
  Submodule.liftQ L.dualAnnihilator (sampleForms B)
    (annihilator_le_sampleForms B)

/-- Auf Klassen ist die induzierte Abbildung die Auswertung auf der Basis. -/
theorem sampleMap_mk (B : Vec i ≃ₗ[F] L) (u : Module.Dual F (Target d)) :
    sampleMap B (L.dualAnnihilator.mkQ u) = sampleForms B u :=
  rfl

/-- Eine Form mit verschwindenden Koordinaten verschwindet auf `L`. -/
theorem sampleMap_injective (B : Vec i ≃ₗ[F] L) :
    Function.Injective (sampleMap B) := by
  refine LinearMap.ker_eq_bot.mp ?_
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective L.dualAnnihilator v
  have hc : sampleForms B u = 0 :=
    (sampleMap_mk B u).symm.trans (LinearMap.mem_ker.mp hv)
  -- Die Form verschwindet auf allen Bildern von `B`.
  have hz : ∀ w : Vec i, u (B w).val = 0 := fun w =>
    (sampleForms_value B u w).trans
      (Finset.sum_eq_zero fun j _ =>
        (congrArg (fun c : F => w j * c) (congrFun hc j)).trans
          (mul_zero (w j)))
  -- Da `B` surjektiv ist, liegt die Form im Annihilator.
  have hu : u ∈ L.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    have h := hz (B.symm ⟨x, hx⟩)
    rw [B.apply_symm_apply] at h
    exact h
  exact (Submodule.mem_bot F).mpr
    ((Submodule.Quotient.mk_eq_zero L.dualAnnihilator).mpr hu)

/-- Quotient und Koordinatenraum haben dieselbe Dimension. -/
theorem sample_finrank (B : Vec i ≃ₗ[F] L) :
    Module.finrank F (Source L) = Module.finrank F (Vec i) :=
  (source_finrank L).trans B.finrank_eq.symm

/-- Aus Dimensionsgründen ist die Koordinatenabbildung bijektiv. -/
theorem sampleMap_bijective (B : Vec i ≃ₗ[F] L) :
    Function.Bijective (sampleMap B) :=
  ⟨sampleMap_injective B,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (sample_finrank B)).mp (sampleMap_injective B)⟩

/-- Die zu einer Basis von `L` gehörenden Koordinaten auf `Source L`. -/
noncomputable def sample (B : Vec i ≃ₗ[F] L) : Source L ≃ₗ[F] Vec i :=
  LinearEquiv.ofBijective (sampleMap B) (sampleMap_bijective B)

/-- Die Koordinaten einer Klasse sind die Werte auf den Basisvektoren. -/
theorem sample_mk (B : Vec i ≃ₗ[F] L) (u : Module.Dual F (Target d))
    (j : Fin i) :
    sample B (L.dualAnnihilator.mkQ u) j = u (B (unit j)).val :=
  rfl

/-- Der Wert einer Form auf einem beliebigen Vektor von `L`, ausgedrückt
durch die Koordinaten ihrer Klasse. -/
theorem sample_value (B : Vec i ≃ₗ[F] L) (u : Module.Dual F (Target d))
    (w : Vec i) :
    u (B w).val =
      ∑ j : Fin i, w j * sample B (L.dualAnnihilator.mkQ u) j :=
  sampleForms_value B u w

end Gruppen2048.Binary.Third.Pairing.Fold
