module

public import Gruppen2048.PcSpaceLift

/-!
# Zählung der Schnitte und Mittelung für freie Spalten

Die Zahl der Bahnen von Unterräumen, die zu einem invarianten Unterraum
disjunkt sind, ergibt sich bereits aus den inneren Summen über eine
rechtsinvariante Familie. Die innere Summe selbst zählt die Paare aus einem
Basiswechsel und einer damit verträglichen freien Spaltenabbildung.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Die Zahl der Bahnen von Unterräumen vom Rang `k`, die zu `K` disjunkt sind,
ergibt sich aus den inneren Summen über eine rechtsinvariante Familie. -/
theorem free_by_family {A I : Type} [Group A] [Fintype A] [Fintype I] [Nonempty I] {d : ℕ}
    (ρ : A →* BasisChange d) {K : Plane d} (hp : Preserves ρ K) (t : I → A)
    (ht : ∀ a : A, ∃ σ : Equiv.Perm I, ∀ i, t i * a = t (σ i)) (k : ℕ) :
    number ρ (freePredicate K k) =
      (∑ i, freeInner K (ρ (t i)) k) / (Fintype.card I * frames k k) := by
  -- Die Anzahl der Basiswechsel des Definitionsraums ist positiv.
  have hframes : 0 < frames k k := by
    letI := finite_basis k
    rw [← basis_count]
    exact Nat.card_pos
  -- Die Gesamtsumme zerfällt definitionsgemäß in die inneren Summen.
  have hinner : (∑ a : A, freeInner K (ρ a) k) = freeSum ρ K k := rfl
  -- Die Familiensumme ist das passende Vielfache der Bahnenzahl.
  have hS : (∑ i : I, freeInner K (ρ (t i)) k) =
      freeOrbits ρ hp k * (Fintype.card I * frames k k) := by
    have hA : 0 < Nat.card A := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hA
    calc
      (∑ i : I, freeInner K (ρ (t i)) k) * Nat.card A =
          (∑ a : A, freeInner K (ρ a) k) * Fintype.card I :=
        sum_right_invariant t ht (fun a => freeInner K (ρ a) k)
      _ = freeSum ρ K k * Fintype.card I := by rw [hinner]
      _ = freeOrbits ρ hp k * (Nat.card A * frames k k) * Fintype.card I := by
        rw [freeSum_eq ρ hp k]
      _ = freeOrbits ρ hp k * (Fintype.card I * frames k k) * Nat.card A := by
        ac_rfl
  -- Bahnen freier Spalten entsprechen den Bahnen der Unterräume.
  rw [← free_range_orbits ρ hp k, hS]
  exact (Nat.mul_div_cancel _ (Nat.mul_pos Fintype.card_pos hframes)).symm

/-- Die Paare aus einem Basiswechsel und einer verträglichen, zum Kern von `π`
freien Spaltenabbildung werden durch die innere Summe gezählt. -/
theorem varyingLift_card {d k : ℕ} (π : Vec d →ₗ[F] Vec k) (g : BasisChange d) :
    Nat.card (VaryingLift π g) = freeInner π.ker g k := by
  classical
  letI := bases k
  -- Der Spaltenraum ist endlich, also auch jede Faser.
  haveI : Finite (Columns d k) :=
    Finite.of_injective (fun f : Columns d k => (f : Vec k → Vec d)) DFunLike.coe_injective
  letI : ∀ b : BasisChange k,
      Fintype {f : Columns d k // Avoids π.ker f ∧ f ∈ (difference g b).ker} :=
    fun _ => Fintype.ofFinite _
  change Nat.card (Σ b : BasisChange k,
      {f : Columns d k // Avoids π.ker f ∧ f ∈ (difference g b).ker}) =
    ∑ b : BasisChange k, freeTerm π.ker g b
  -- Die Mächtigkeit der Summe ist die Summe der Mächtigkeiten der Fasern.
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  change Fintype.card {f : Columns d k // Avoids π.ker f ∧ f ∈ (difference g b).ker} =
    Nat.card {f : Columns d k // Avoids π.ker f ∧ f ∈ (difference g b).ker}
  exact Nat.card_eq_fintype_card.symm

end Gruppen2048.Binary.Space
