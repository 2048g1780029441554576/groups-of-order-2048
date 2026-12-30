module

public import Gruppen2048.PcSpaceConj
public import Gruppen2048.PcSpaceCount

/-!
# Mittelung über eine rechtsinvariante Familie

Eine endliche Familie von Gruppenelementen, die unter jeder Rechtstranslation
nur permutiert wird, trifft jedes Gruppenelement gleich oft. Mittelwerte über
die Gruppe lassen sich daher als Mittelwerte über die Familie berechnen. Damit
genügt für die Bahnenzahl auf dem Spaltenraum eine Summe über die Familie.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Der Mittelwert einer Funktion über eine rechtsinvariante Familie stimmt
mit dem Mittelwert über die ganze Gruppe überein (nennerfreie Fassung). -/
theorem sum_right_invariant {A I : Type} [Group A] [Fintype A] [Fintype I] (t : I → A)
    (ht : ∀ a : A, ∃ σ : Equiv.Perm I, ∀ i, t i * a = t (σ i)) (f : A → ℕ) :
    (∑ i, f (t i)) * Nat.card A = (∑ a, f a) * Fintype.card I := by
  -- Erste Zählung: Für festes `i` ist die Linkstranslation mit `t i` bijektiv.
  have h₁ : (∑ i : I, ∑ a : A, f (t i * a)) = Fintype.card I * ∑ a : A, f a := by
    have h : ∀ i : I, (∑ a : A, f (t i * a)) = ∑ a : A, f a := by
      intro i
      exact Equiv.sum_comp (Equiv.mulLeft (t i)) f
    simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Zweite Zählung: Für festes `a` wird die Familie nur permutiert.
  have h₂ : (∑ i : I, ∑ a : A, f (t i * a)) = Fintype.card A * ∑ i : I, f (t i) := by
    have h : ∀ a : A, (∑ i : I, f (t i * a)) = ∑ i : I, f (t i) := by
      intro a
      obtain ⟨σ, hσ⟩ := ht a
      calc
        (∑ i : I, f (t i * a)) = ∑ i : I, f (t (σ i)) :=
          Finset.sum_congr rfl (fun i _ => congrArg f (hσ i))
        _ = ∑ i : I, f (t i) := Equiv.sum_comp σ (fun i => f (t i))
    rw [Finset.sum_comm]
    simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card]
  calc
    (∑ i : I, f (t i)) * Fintype.card A = Fintype.card A * ∑ i : I, f (t i) :=
      Nat.mul_comm _ _
    _ = ∑ i : I, ∑ a : A, f (t i * a) := h₂.symm
    _ = Fintype.card I * ∑ a : A, f a := h₁
    _ = (∑ a : A, f a) * Fintype.card I := Nat.mul_comm _ _

/-- Die Bahnenzahl auf dem Spaltenraum ergibt sich bereits aus den inneren
Summen über eine rechtsinvariante Familie. -/
theorem orbits_by_family {A I : Type} [Group A] [Fintype A] [Fintype I] [Nonempty I] {d : ℕ}
    (ρ : A →* BasisChange d) (t : I → A)
    (ht : ∀ a : A, ∃ σ : Equiv.Perm I, ∀ i, t i * a = t (σ i)) (k : ℕ) :
    allOrbits ρ k = (∑ i, innerSum (ρ (t i)) k) / (Fintype.card I * frames k k) := by
  -- Die Anzahl der Basiswechsel des Definitionsraums ist positiv.
  have hp : 0 < frames k k := by
    letI := finite_basis k
    rw [← basis_count]
    exact Nat.card_pos
  -- Die Familiensumme ist das passende Vielfache der Bahnenzahl.
  have hS : (∑ i : I, innerSum (ρ (t i)) k) =
      allOrbits ρ k * (Fintype.card I * frames k k) := by
    have hA : 0 < Nat.card A := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hA
    calc
      (∑ i : I, innerSum (ρ (t i)) k) * Nat.card A =
          (∑ a : A, innerSum (ρ a) k) * Fintype.card I :=
        sum_right_invariant t ht (fun a => innerSum (ρ a) k)
      _ = fixedSum ρ k * Fintype.card I := by rw [fixedSum_inner]
      _ = allOrbits ρ k * (Nat.card A * frames k k) * Fintype.card I := by
        rw [fixedSum_eq]
      _ = allOrbits ρ k * (Fintype.card I * frames k k) * Nat.card A := by
        ac_rfl
  rw [hS]
  exact (Nat.mul_div_cancel _ (Nat.mul_pos Fintype.card_pos hp)).symm

end Gruppen2048.Binary.Space
