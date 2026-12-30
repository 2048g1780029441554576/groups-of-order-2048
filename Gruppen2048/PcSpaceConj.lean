module

public import Gruppen2048.PcSpaceFixed
public import Gruppen2048.Conjugacy

/-!
# Konjugationsinvarianz der Fixpunktbeiträge auf dem Spaltenraum

Der Beitrag eines Paares von Basiswechseln hängt nur von den beiden
Konjugationsklassen ab. Daher lässt sich die innere Summe über alle
Basiswechsel des Definitionsraums durch eine gewichtete Summe über eine
zertifizierte Repräsentantenliste ersetzen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Konjugierte Gruppenelemente haben gleich viele Fixpunkte. -/
private theorem card_fixedBy_of_isConj {G V : Type} [Group G] [MulAction G V]
    {a b : G} (h : IsConj a b) :
    Nat.card (MulAction.fixedBy V a) = Nat.card (MulAction.fixedBy V b) := by
  obtain ⟨s, rfl⟩ := isConj_iff.mp h
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm s) ?_
  intro v
  change a • v = v ↔ (s * a * s⁻¹) • (s • v) = s • v
  rw [mul_smul, inv_smul_smul, mul_smul]
  exact (MulAction.toPerm s).injective.eq_iff.symm

/-- Der Beitrag ist in beiden Argumenten konjugationsinvariant. Zum Beweis
wird die Wirkung der vollen Gruppe über die Identität betrachtet. -/
theorem contribution_isConj {d k : ℕ} {g g' : BasisChange d} {b b' : BasisChange k}
    (hg : IsConj g g') (hb : IsConj b b') :
    contribution g b = contribution g' b' := by
  letI := columnsAction (MonoidHom.id (BasisChange d)) k
  -- Konjugation im direkten Produkt erfolgt komponentenweise.
  have hp : IsConj (g, b) (g', b') := by
    obtain ⟨u, hu⟩ := isConj_iff.mp hg
    obtain ⟨v, hv⟩ := isConj_iff.mp hb
    exact isConj_iff.mpr ⟨(u, v), Prod.ext hu hv⟩
  have h₁ : contribution g b =
      Nat.card (MulAction.fixedBy (Columns d k) (g, b)) :=
    fixed_card (MonoidHom.id (BasisChange d)) (g, b)
  have h₂ : contribution g' b' =
      Nat.card (MulAction.fixedBy (Columns d k) (g', b')) :=
    fixed_card (MonoidHom.id (BasisChange d)) (g', b')
  exact h₁.trans ((card_fixedBy_of_isConj hp).trans h₂.symm)

/-- Innere Fixpunktsumme zu einem festen Basiswechsel des Zielraums. -/
noncomputable def innerSum {d : ℕ} (g : BasisChange d) (k : ℕ) : ℕ :=
  letI := bases k
  ∑ b : BasisChange k, contribution g b

/-- Die innere Summe ist eine gewichtete Summe über Klassenvertreter. -/
theorem innerSum_reps {d k : ℕ} (g : BasisChange d) {xs : List (BasisChange k × ℕ)}
    (hx : ClassList xs) :
    innerSum g k = (xs.map (fun x => x.2 * contribution g x.1)).sum := by
  letI := bases k
  change (∑ b : BasisChange k, contribution g b) = _
  exact hx.sum_eq (fun b => contribution g b)
    (fun _ _ h => contribution_isConj (IsConj.refl g) h)

/-- Die gesamte Fixpunktsumme zerfällt in die inneren Summen. -/
theorem fixedSum_inner {A : Type} [Group A] [Fintype A] {d : ℕ}
    (ρ : A →* BasisChange d) (k : ℕ) :
    fixedSum ρ k = ∑ a : A, innerSum (ρ a) k := by
  rfl

end Gruppen2048.Binary.Space
