module

public import Gruppen2048.PcSpaceAverage

/-!
# Einschränkung einer rechtsinvarianten Familie auf eine Untergruppe

Eine Familie `t : I → A`, die unter jeder Rechtstranslation nur permutiert wird,
bleibt rechtsinvariant, wenn man sie auf die Indizes mit `t i ∈ H` einschränkt.
Kommt die Eins in der Familie vor, so ist die eingeschränkte Familie nicht leer.
Die Bahnenzahl unter `H` lässt sich dann allein aus ihr berechnen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Die Teilfamilie aller Einträge, die in der Untergruppe `H` liegen. -/
def subtable {A I : Type} [Group A] (H : Subgroup A) (t : I → A)
    (i : {i : I // t i ∈ H}) : H :=
  ⟨t i.val, i.property⟩

/-- Die Einschränkung einer rechtsinvarianten Familie auf eine Untergruppe ist
wieder rechtsinvariant. -/
theorem subtable_invariant {A I : Type} [Group A] (H : Subgroup A) (t : I → A)
    (ht : ∀ a : A, ∃ σ : Equiv.Perm I, ∀ i, t i * a = t (σ i)) :
    ∀ a : H, ∃ σ : Equiv.Perm {i : I // t i ∈ H},
      ∀ i, subtable H t i * a = subtable H t (σ i) := by
  intro a
  obtain ⟨σ, hσ⟩ := ht a.val
  -- Die Permutation erhält die Zugehörigkeit zur Untergruppe.
  have hmem : ∀ i : I, t i ∈ H ↔ t (σ i) ∈ H := by
    intro i
    rw [← hσ i]
    constructor
    · intro hi
      exact H.mul_mem hi a.property
    · intro hi
      have h := H.mul_mem hi (H.inv_mem a.property)
      rwa [mul_inv_cancel_right] at h
  refine ⟨Equiv.subtypeEquiv σ hmem, fun i => ?_⟩
  -- Gleichheit in `H` wird in der umgebenden Gruppe geprüft.
  apply Subtype.ext
  change t i.val * a.val = t (σ i.val)
  exact hσ i.val

/-- Die Bahnenzahl unter einer Untergruppe `H` ergibt sich aus den inneren Summen
über die auf `H` eingeschränkte Familie. -/
theorem subtable_orbits {A I : Type} [Group A] [Finite A] [Finite I] {d : ℕ}
    (H : Subgroup A) (t : I → A)
    (ht : ∀ a : A, ∃ σ : Equiv.Perm I, ∀ i, t i * a = t (σ i))
    (hid : ∃ i, t i = 1) (ρ : H →* BasisChange d) (k : ℕ) :
    letI := Fintype.ofFinite {i : I // t i ∈ H}
    allOrbits ρ k = (∑ i, innerSum (ρ (subtable H t i)) k) /
      (Nat.card {i : I // t i ∈ H} * frames k k) := by
  letI : Fintype {i : I // t i ∈ H} := Fintype.ofFinite {i : I // t i ∈ H}
  letI : Fintype H := Fintype.ofFinite H
  -- Der Index der Eins liegt in der eingeschränkten Indexmenge.
  obtain ⟨i₀, hi₀⟩ := hid
  have h₀ : t i₀ ∈ H := by
    rw [hi₀]
    exact H.one_mem
  haveI : Nonempty {i : I // t i ∈ H} := ⟨⟨i₀, h₀⟩⟩
  -- Nun greift die Familienformel für die Gruppe `H`.
  have h := orbits_by_family ρ (subtable H t) (subtable_invariant H t ht) k
  rw [← Nat.card_eq_fintype_card] at h
  exact h

end Gruppen2048.Binary.Space
