module

public import Gruppen2048.PcSpaceAvoid

/-!
# Fixpunkte auf den freien Spalten

Die Burnside-Formel für diejenigen Spalten, deren Bilder modulo dem
verbotenen Unterraum unabhängig sind. Ein Fixpunkt der eingeschränkten
Wirkung ist eine freie Spaltenabbildung im Kern des Differenzoperators.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d k : ℕ}

/-- Eine freie Spaltenabbildung ist genau dann fest, wenn die zugrunde
liegende lineare Abbildung im Kern des Differenzoperators liegt. -/
theorem free_fixed_iff (ρ : A →* BasisChange d) {K : Plane d}
    (hp : Preserves ρ K) (g : A × BasisChange k) (f : FreeColumns K k) :
    letI := freeAction ρ hp k
    g • f = f ↔ f.val ∈ (difference (ρ g.1) g.2).ker := by
  constructor
  · intro h
    have e : (ρ g.1).toLinearMap.comp (f.val.comp g.2.symm.toLinearMap) = f.val :=
      congrArg Subtype.val h
    exact (fixed_iff ρ g f.val).mp e
  · intro h
    have e : (ρ g.1).toLinearMap.comp (f.val.comp g.2.symm.toLinearMap) = f.val :=
      (fixed_iff ρ g f.val).mpr h
    exact Subtype.ext e

/-- Der Term `freeTerm` zählt die Fixpunkte auf den freien Spalten. -/
theorem free_fixed_card (ρ : A →* BasisChange d) {K : Plane d}
    (hp : Preserves ρ K) (g : A × BasisChange k) :
    letI := freeAction ρ hp k
    freeTerm K (ρ g.1) g.2 = Nat.card (MulAction.fixedBy (FreeColumns K k) g) := by
  letI := freeAction ρ hp k
  -- Zuerst wird die Fixpunktbedingung durch die Kernbedingung ersetzt.
  have hc : Nat.card (MulAction.fixedBy (FreeColumns K k) g) =
      Nat.card {f : FreeColumns K k // f.val ∈ (difference (ρ g.1) g.2).ker} :=
    Nat.card_congr (Equiv.subtypeEquivRight (free_fixed_iff ρ hp g))
  -- Danach werden die beiden geschachtelten Teiltypen zusammengefasst.
  have hs : Nat.card {f : FreeColumns K k // f.val ∈ (difference (ρ g.1) g.2).ker} =
      Nat.card {f : Columns d k // Avoids K f ∧ f ∈ (difference (ρ g.1) g.2).ker} :=
    Nat.card_congr
      { toFun := fun f => ⟨f.val.val, f.val.property, f.property⟩
        invFun := fun f => ⟨⟨f.val, f.property.1⟩, f.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact (hc.trans hs).symm

/-- Die Summe aller Fixpunktzahlen auf den freien Spalten. -/
noncomputable def freeSum [Fintype A] (ρ : A →* BasisChange d) (K : Plane d) (k : ℕ) : ℕ :=
  letI := bases k
  ∑ a : A, ∑ b : BasisChange k, freeTerm K (ρ a) b

/-- Die Burnside-Formel für die freien Spalten. -/
theorem freeSum_eq [Fintype A] (ρ : A →* BasisChange d) {K : Plane d}
    (hp : Preserves ρ K) (k : ℕ) :
    freeSum ρ K k = freeOrbits ρ hp k * (Nat.card A * frames k k) := by
  classical
  letI := freeAction ρ hp k
  letI := bases k
  letI : Finite (Columns d k) :=
    Finite.of_injective (fun f : Columns d k => (f : Vec k → Vec d)) DFunLike.coe_injective
  letI := Fintype.ofFinite (FreeColumns K k)
  letI := Fintype.ofFinite
    (Quotient (MulAction.orbitRel (A × BasisChange k) (FreeColumns K k)))
  -- Das Lemma von Burnside für die eingeschränkte Wirkung.
  have burn : ∑ g : A × BasisChange k, Nat.card (MulAction.fixedBy (FreeColumns K k) g) =
      Nat.card (Quotient (MulAction.orbitRel (A × BasisChange k) (FreeColumns K k))) *
        Nat.card (A × BasisChange k) := by
    simp only [Nat.card_eq_fintype_card]
    exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (A × BasisChange k) (FreeColumns K k)
  -- Die Ordnung der wirkenden Gruppe.
  have order : Nat.card (A × BasisChange k) = Nat.card A * frames k k := by
    rw [Nat.card_prod, basis_count]
  calc
    freeSum ρ K k = ∑ g : A × BasisChange k, freeTerm K (ρ g.1) g.2 :=
      (Fintype.sum_prod_type
        (fun g : A × BasisChange k => freeTerm K (ρ g.1) g.2)).symm
    _ = ∑ g : A × BasisChange k, Nat.card (MulAction.fixedBy (FreeColumns K k) g) :=
      Finset.sum_congr rfl (fun g _ => free_fixed_card ρ hp g)
    _ = Nat.card (Quotient (MulAction.orbitRel (A × BasisChange k) (FreeColumns K k))) *
        Nat.card (A × BasisChange k) := burn
    _ = freeOrbits ρ hp k * (Nat.card A * frames k k) :=
      congrArg (fun n : ℕ => freeOrbits ρ hp k * n) order

end Gruppen2048.Binary.Space
