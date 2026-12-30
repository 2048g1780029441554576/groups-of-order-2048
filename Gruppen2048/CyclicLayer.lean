module

public import Gruppen2048.Parent
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Atoms.Finite

/-!
# Eindimensionale zweite Schicht

Hat das zweite Glied P₂ Index zwei in P₁, so ist P₂ bereits die von
den Quadraten in P₁ erzeugte Untergruppe. Daraus folgt die Zyklizität
von P₁ selbst. Die Reduktion arbeitet nacheinander modulo der Quadrate
in P₁ und modulo dem dritten Glied.
-/

@[expose] public section

namespace Gruppen2048

open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

/-- Zwischen zwei Untergruppen mit relativem Index zwei gibt es
keine echte Zwischenstufe. -/
private theorem no_middle {A B C : Subgroup G} (h : Nat.card B = Nat.card A * 2)
    (hAC : A < C) (hCB : C ≤ B) : B ≤ C := by
  by_contra hn
  have hc := Subgroup.card_lt_of_lt (lt_of_le_not_ge hCB hn)
  have ha := Subgroup.card_lt_of_lt hAC
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hCB
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    have hu := Nat.mul_le_mul_left (Nat.card C) (show k ≤ 1 by omega)
    rw [← hk, mul_one] at hu
    omega
  have hu := Nat.mul_le_mul_left (Nat.card C) hk2
  rw [← hk] at hu
  omega

/-- Sind die Quadrate in P₁ trivial und ist P₂ zentral, so liegt
auch jedes Quadrat von G im Zentrum. -/
private theorem squares_central (h : Nat.card (series G 1) = Nat.card (series G 2) * 2)
    (hs : ∀ u ∈ series G 1, u ^ 2 = 1) (hz : series G 2 ≤ Subgroup.center G)
    (x : G) : x ^ 2 ∈ Subgroup.center G := by
  by_cases hx : x ^ 2 ∈ series G 2
  · exact hz hx
  let C := series G 1 ⊓ Subgroup.centralizer ({x} : Set G)
  have hC : series G 2 < C := by
    apply lt_of_le_not_ge
    · exact le_inf (series_antitone (by decide : 1 ≤ 2))
        (hz.trans (Subgroup.center_le_centralizer _))
    · intro hle
      have hx1 : x ^ 2 ∈ series G 1 := pow_mem_series x 1
      exact hx (hle ⟨hx1, Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x).pow_left 2)⟩)
  have hall : series G 1 ≤ C := no_middle h hC inf_le_left
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hcomm : ⁅x, y⁆ ∈ series G 1 :=
    Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hc : Commute x ⁅x, y⁆ :=
    (Subgroup.mem_centralizer_singleton_iff.mp (hall hcomm).2).symm
  symm
  rw [← commutatorElement_eq_one_iff_mul_comm, ← hc.commutatorElement_pow_left, hs _ hcomm]

/-- Teilen durch eine Untergruppe von P₂ ändert den Index [P₁ : P₂] nicht. -/
private theorem second_index_quotient {N : Subgroup G} [N.Normal]
    (h : Nat.card (series G 1) = Nat.card (series G 2) * 2) (hN : N ≤ series G 2) :
    Nat.card (series (G ⧸ N) 1) = Nat.card (series (G ⧸ N) 2) * 2 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N))
  rw [series_quotient_card_mul (hN.trans (series_antitone (by decide : 1 ≤ 2))),
    Nat.mul_right_comm, series_quotient_card_mul hN, h]

omit [Finite G] in
private theorem quotient_square {N : Subgroup G} [N.Normal]
    (hs : ∀ u ∈ series G 1, u ^ 2 ∈ N) :
    ∀ v ∈ series (G ⧸ N) 1, v ^ 2 = 1 := by
  rw [← series_map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)]
  rintro _ ⟨u, hu, rfl⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (hs u hu)

/-- Wenn P₁ bereits elementarabelsch ist, folgt aus der Rechnung modulo
P₃ zunächst P₂ = P₃ und wegen des strikten Abstiegs dann P₂ = 1. -/
private theorem collapse_second (hp : IsPGroup 2 G)
    (h : Nat.card (series G 1) = Nat.card (series G 2) * 2)
    (hs : ∀ u ∈ series G 1, u ^ 2 = 1) : series G 2 = ⊥ := by
  let N := series G 3
  have h3 : series (G ⧸ N) 3 = ⊥ := (series_quotient_eq_bot_iff N 3).mpr le_rfl
  have hz := ((series_succ_eq_bot_iff 2).mp h3).2
  have hq := second_index_quotient (N := N) h (series_antitone (by decide : 2 ≤ 3))
  have hs' := quotient_square (N := N) (fun u hu => (hs u hu).symm ▸ N.one_mem)
  have he : series (G ⧸ N) 2 = ⊥ := by
    refine (series_succ_eq_bot_iff 1).mpr ⟨hs', ?_⟩
    rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact squares_central hq hs' hz x
  have hle : series G 2 ≤ series G 3 := (series_quotient_eq_bot_iff N 2).mp he
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  by_contra hnz
  exact (series_strict hn hnz).not_ge hle

/-- Der Index zwei des Quadraterzeugnisses erzwingt eine einzige maximale
Untergruppe. Eine nichtzyklische 2-Gruppe hätte zwei verschiedene. -/
private theorem cyclic_of_square_index (hp : IsPGroup 2 G)
    (h : Nat.card G = Nat.card (series G 1) * 2) : IsCyclic G := by
  let : Group.IsNilpotent G := hp.isNilpotent
  have uniq (M : Subgroup G) (hm : M.index = 2) : series G 1 = M := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [series_one_eq]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      exact Subgroup.sq_mem_of_index_two hm x
    · have hM := M.card_mul_index
      rw [hm, h] at hM
      omega
  by_contra hn
  obtain ⟨A, B, hne, hA, hB⟩ := hp.not_isCyclic_iff_exists_ne_index_eq_prime.mp hn
  exact hne ((uniq A hA).symm.trans (uniq B hB))

/-- Ist die zweite Schicht von Dimension eins, so ist P₂ genau die
Untergruppe, die von den Quadraten der Elemente von P₁ erzeugt wird. -/
theorem first_square_eq_second {n : ℕ} (hG : Nat.card G = 2 ^ n)
    (h : Nat.card (series G 1) = Nat.card (series G 2) * 2) :
    (series (series G 1) 1).map (series G 1).subtype = series G 2 := by
  let S := (series (series G 1) 1).map (series G 1).subtype
  have hS : S ≤ series G 2 := by
    unfold S
    rw [series_one_eq (G := series G 1), MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [map_pow]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨_, x.property, rfl⟩)
  have hs (u : G) (hu : u ∈ series G 1) : u ^ 2 ∈ S := by
    let x : series G 1 := ⟨u, hu⟩
    exact ⟨x ^ 2, pow_mem_series x 1, rfl⟩
  have hp := (IsPGroup.of_card hG).to_quotient S
  have he := collapse_second hp (second_index_quotient h hS) (quotient_square hs)
  exact le_antisymm hS ((series_quotient_eq_bot_iff S 2).mp he)

/-- Ist [P₁ : P₂] = 2, so ist das gesamte erste Glied zyklisch. -/
theorem cyclic_of_second_one {n : ℕ} (hG : Nat.card G = 2 ^ n)
    (h : Nat.card (series G 1) = Nat.card (series G 2) * 2) : IsCyclic (series G 1) := by
  apply cyclic_of_square_index ((IsPGroup.of_card hG).to_subgroup (series G 1))
  have hc := first_square_eq_second hG h
  rw [← hc, Subgroup.card_map_of_injective (series G 1).subtype_injective] at h
  exact h

end Gruppen2048
