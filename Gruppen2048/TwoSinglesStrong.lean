module

public import Gruppen2048.TwoSingles

/-!
# Bei zweidimensionaler zweiter Schicht genügt die fünfte Schicht allein

Wenn P₂ abelsch ist, spielt die Dimension von P₃/P₄ im Widerspruch
keine Rolle. Es genügt, die Quadrate und die Kommutatoren aus P₂ einzeln
zu behandeln. Keiner dieser Erzeuger kann alle Richtungen von P₅ liefern.
-/

@[expose] public section

namespace Gruppen2048.TwoSingles

open scoped commutatorElement
open LastPair ThirdSingle SingleGrowth

variable {G : Type} [Group G] [Finite G]

theorem abelian_bound (hend : series G 6 = ⊥)
    (h4 : Nat.card (series G 4) = Nat.card (series G 5) * 2)
    (hs : ∀ u : series G 3, (u : G) ^ 2 ∈ series G 5)
    (hc : C G = ⊥) : Nat.card (series G 5) ≤ 2 := by
  by_contra! h5
  have hex := next_exp (by decide : 1 ≤ 3) hend hs
  have check (t : series G 3) (N : Subgroup G) (hn : Nat.card N ≤ 2)
      (ht : ∀ w : series G 1, ⁅t.val,w.val⁆ ∈ N) (z : G) : ⁅t.val,z⁆ ∈ series G 5 := by
    by_contra hz
    have hl := from_first hend h4 hex t z hz
    have hle : series G 5 ≤ N := by
      refine hl.trans ?_
      rintro _ ⟨w,rfl⟩
      exact ht w
    exact h5.not_ge ((Subgroup.card_le_of_le hle).trans hn)
  have gen (z : G) : series G 3 ≤ relative (series G 5) z := by
    apply (generated (i := 2) _).mpr
    constructor
    · intro v
      apply mem_relative.mpr
      refine check ⟨_,square_mem v⟩ ⊥ (by rw [Subgroup.card_bot]; decide) ?_ z
      intro w
      change ⁅v.val ^ 2,w.val⁆ = 1
      have hw : ⁅v.val,w.val⁆ ∈ series G 4 := comm_first v w.val w.property
      have hu := comm_23 hend v _ (series_antitone (by decide : 3 ≤ 4) hw)
      exact (hu.commutatorElement_pow_left 2).symm.trans (hex ⟨_,hw⟩)
    · intro v y
      let N := (bracketLeft (i := 4) hend y).range
      have hN : Nat.card N ≤ 2 := image_bound (series_antitone (by decide : 4 ≤ 5))
        h4 _ (bracket_trivial hend y)
      have hn : N ≤ Subgroup.center G := by
        rintro _ ⟨w,rfl⟩
        exact ((series_succ_eq_bot_iff 5).mp hend).2 (bracket_mem w y)
      let : N.Normal := Subgroup.normal_of_le_center hn
      apply mem_relative.mpr
      refine check ⟨_,bracket_mem v y⟩ N hN ?_ z
      intro w
      change ⁅⁅v.val,y⁆,w.val⁆ ∈ N
      apply hall
      · exact ⟨⟨_,rev_inv (comm_first v w.val w.property)⟩,rfl⟩
      · apply (show C G ≤ N by rw [hc]; exact bot_le)
        apply Subgroup.commutator_mem_commutator _ ((U G).inv_mem v.property)
        rw [← commutatorElement_inv]
        exact (U G).inv_mem (bracket_mem w y⁻¹)
  obtain ⟨u,z,hz⟩ := choose_bracket h4 hs
  exact hz (mem_relative.mp (gen z u.property))

theorem second_bound (hend : series G 6 = ⊥)
    (h1 : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (h4 : Nat.card (series G 4) = Nat.card (series G 5) * 2) :
    Nat.card (series G 5) ≤ 2 := by
  by_cases hs : ∀ u : series G 3, (u : G) ^ 2 ∈ series G 5
  · exact abelian_bound hend h4 hs
      (abelian_of_second hend h1 (next_exp (by decide : 1 ≤ 3) hend hs))
  · push Not at hs
    obtain ⟨u,hu⟩ := hs
    exact bound_of_square hend (by decide : 1 ≤ 3) h4 u hu

end Gruppen2048.TwoSingles

namespace Gruppen2048

theorem two_singles_strong (t : T)
    (h : layer t 1 = 2 ∨ (layer t 2 = 2 ∧ layer t 3 = 1))
    (h4 : layer t 4 = 1) : layer t 5 ≤ 1 := by
  rcases h with h | ⟨h,h3⟩
  · obtain ⟨a,rfl⟩ := Quotient.exists_rep t
    change layer (isoType a) 1 = 2 at h
    change layer (isoType a) 4 = 1 at h4
    let R := Carrier a ⧸ series (Carrier a) 6
    have hend : series R 6 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
    have he := LastPair.quotient_layer a (j := 1) (n := 6) (by decide)
    have hi := LastPair.quotient_layer a (j := 4) (n := 6) (by decide)
    have hj := LastPair.quotient_layer a (j := 5) (n := 6) le_rfl
    rw [h] at he
    rw [h4, pow_one] at hi
    rw [hend, Subgroup.card_bot, one_mul] at hj
    have hb : Nat.card (series R 5) ≤ 2 ^ 1 := TwoSingles.second_bound hend he hi
    rw [hj] at hb
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  · exact two_singles t (.inr h) h3 h4

end Gruppen2048
