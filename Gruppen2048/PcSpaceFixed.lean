module

public import Gruppen2048.PcSpaceDefs

/-!
# Fixpunkte auf dem Raum der Spalten

Bei festem Basiswechsel muss die Matrix der Abbildung eine lineare
Gleichung erfüllen. Der Kern des Differenzoperators zählt die Fixpunkte.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d k : ℕ}

def difference (g : BasisChange d) (b : BasisChange k) :
    Columns d k →ₗ[F] Columns d k where
  toFun f := g.toLinearMap.comp f - f.comp b.toLinearMap
  map_add' f h := by ext x; simp [add_sub_add_comm]
  map_smul' c f := by ext x; simp [smul_sub]

theorem fixed_iff (ρ : A →* BasisChange d) (g : A × BasisChange k) (f : Columns d k) :
    letI := columnsAction ρ k
    g • f = f ↔ f ∈ (difference (ρ g.1) g.2).ker := by
  rw [LinearMap.mem_ker]
  change ((ρ g.1).toLinearMap.comp (f.comp g.2.symm.toLinearMap) = f) ↔
    (ρ g.1).toLinearMap.comp f - f.comp g.2.toLinearMap = 0
  rw [sub_eq_zero]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have e := LinearMap.congr_fun h (g.2 x)
    change ρ g.1 (f (g.2.symm (g.2 x))) = f (g.2 x) at e
    rw [g.2.symm_apply_apply] at e
    exact e
  · intro h
    apply LinearMap.ext
    intro x
    have e := LinearMap.congr_fun h (g.2.symm x)
    change ρ g.1 (f (g.2.symm x)) = f (g.2 (g.2.symm x)) at e
    rw [g.2.apply_symm_apply] at e
    exact e

noncomputable def contribution (g : BasisChange d) (b : BasisChange k) :=
  2 ^ Module.finrank F (difference g b).ker

theorem fixed_card (ρ : A →* BasisChange d) (g : A × BasisChange k) :
    letI := columnsAction ρ k
    contribution (ρ g.1) g.2 = Nat.card (MulAction.fixedBy (Columns d k) g) := by
  letI := columnsAction ρ k
  have hc : Nat.card (MulAction.fixedBy (Columns d k) g) =
      Nat.card (difference (ρ g.1) g.2).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fixed_iff ρ g))
  rw [hc,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]
  rfl

noncomputable def fixedSum [Fintype A] (ρ : A →* BasisChange d) (k : ℕ) : ℕ :=
  letI := bases k
  ∑ a : A, ∑ b : BasisChange k, contribution (ρ a) b

theorem fixedSum_eq [Fintype A] (ρ : A →* BasisChange d) (k : ℕ) :
    fixedSum ρ k = allOrbits ρ k * (Nat.card A * frames k k) := by
  classical
  letI := columnsAction ρ k
  letI := bases k
  letI : Finite (Columns d k) := Finite.of_injective (fun f : Columns d k => (f : Vec k → Vec d)) DFunLike.coe_injective
  letI := Fintype.ofFinite (Columns d k)
  letI := Fintype.ofFinite (Quotient (MulAction.orbitRel (A × BasisChange k) (Columns d k)))
  have h : fixedSum ρ k =
      ∑ g : A × BasisChange k, contribution (ρ g.1) g.2 :=
    (Fintype.sum_prod_type (fun g : A × BasisChange k => contribution (ρ g.1) g.2)).symm
  rw [h, ← basis_count, ← Nat.card_prod, allOrbits]
  simp only [fixed_card ρ, Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (A × BasisChange k) (Columns d k)

end Gruppen2048.Binary.Space
