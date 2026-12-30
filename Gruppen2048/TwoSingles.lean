module

public import Gruppen2048.TwoSinglesHall

/-!
# Auf die Schichten vier und fünf der Dimension eins folgt hier keine Verzweigung

Ist die zweite oder dritte Schicht zweidimensional, so liefert das
Kommutatorbild von P₂ höchstens eine Gerade. Bei zu großem P₅ erzwingt
Hall-Witt zunächst die Kommutativität von P₂ und anschließend den
Widerspruch, dass P₃ modulo P₄ keinen Erzeuger hat.
-/

@[expose] public section

namespace Gruppen2048.TwoSingles

open scoped commutatorElement
open LastPair ThirdSingle SingleGrowth

variable {G : Type} [Group G] [Finite G]

theorem abelian_of_large (hend : series G 6 = ⊥)
    (h3 : Nat.card (series G 3) = Nat.card (series G 4) * 2)
    (h4 : Nat.card (series G 4) = Nat.card (series G 5) * 2)
    (h5 : 2 < Nat.card (series G 5))
    (hc : Nat.card (C G) ≤ 2) : C G = ⊥ := by
  have hn : ¬series G 5 ≤ C G := fun h =>
    h5.not_ge ((Subgroup.card_le_of_le h).trans hc)
  have hs : ∀ u : series G 3, (u : G) ^ 2 ∈ series G 5 := by
    intro u
    by_contra hu
    exact h5.not_ge (bound_of_square (i := 3) hend (by decide) h4 u hu)
  have hex := next_exp (by decide : 1 ≤ 3) hend hs
  obtain ⟨t,y,ht⟩ : ∃ (t : series G 4) (y : G), ⁅t.val,y⁆ ∉ C G := by
    by_contra! h
    exact hn ((generated (i := 4) _).mpr ⟨fun u => by rw [hex u]; exact (C G).one_mem,h⟩)
  apply abelian_of_size inf_le_left (small_kernel h3 y)
  rintro v ⟨hv,hy⟩
  let a : U G := ⟨v,hv⟩
  have hw (w : series G 1) : ⁅a.val,w.val⁆ ∈ series G 5 := by
    by_contra hout
    exact ht (span (series_antitone (by decide : 4 ≤ 5)) h4 (bracketLeft (i := 4) hend y)
      (bracket_trivial hend y) ⟨_,comm_first a w.val w.property⟩ hout
      (N := C G) (hall_first hend a y (mem_relative.mp hy) w) t)
  have hb (x : G) : ⁅a.val,x⁆ ∈ series G 4 := by
    by_contra hx
    apply hn
    refine (large_first hend h3 h4 h5 ⟨_,bracket_mem a x⟩ hx).trans ?_
    rintro _ ⟨w,rfl⟩
    exact hall_second hend a hw x w
  exact hall_third hend a hw hb

theorem impossible (hend : series G 6 = ⊥)
    (h3 : Nat.card (series G 3) = Nat.card (series G 4) * 2)
    (h4 : Nat.card (series G 4) = Nat.card (series G 5) * 2)
    (h5 : 2 < Nat.card (series G 5))
    (hc : C G = ⊥) : False := by
  have hex := next_exp (by decide : 1 ≤ 3) hend (fun u => by
    by_contra hu
    exact h5.not_ge (bound_of_square hend (by decide : 1 ≤ 3) h4 u hu))
  have hs (v : series G 2) : v.val ^ 2 ∈ series G 4 := by
    by_contra h
    have hl := large_first hend h3 h4 h5 ⟨_,square_mem v⟩ h
    have hh : series G 5 ≤ ⊥ := by
      refine hl.trans ?_
      rintro _ ⟨w,rfl⟩
      change ⁅v.val ^ 2,w.val⁆ = 1
      have hw : ⁅v.val,w.val⁆ ∈ series G 4 := comm_first v w.val w.property
      have hu := comm_23 hend v _ (series_antitone (by decide : 3 ≤ 4) hw)
      exact (hu.commutatorElement_pow_left 2).symm.trans (hex ⟨_,hw⟩)
    have h1 := Subgroup.card_le_of_le hh
    rw [Subgroup.card_bot] at h1
    omega
  obtain ⟨v,y,hy⟩ := choose_bracket h3 hs
  let N := (bracketLeft (i := 4) hend y).range
  have hN : Nat.card N ≤ 2 := image_bound (series_antitone (by decide : 4 ≤ 5))
    h4 _ (bracket_trivial hend y)
  have hn : N ≤ Subgroup.center G := by
    rintro _ ⟨w,rfl⟩
    exact ((series_succ_eq_bot_iff 5).mp hend).2 (bracket_mem w y)
  let : N.Normal := Subgroup.normal_of_le_center hn
  have hle : series G 5 ≤ N := by
    refine (large_first hend h3 h4 h5 ⟨_,bracket_mem v y⟩ hy).trans ?_
    rintro _ ⟨w,rfl⟩
    change ⁅⁅v.val,y⁆,w.val⁆ ∈ N
    apply hall
    · exact ⟨⟨_,rev_inv (comm_first v w.val w.property)⟩,rfl⟩
    · apply (show C G ≤ N by rw [hc]; exact bot_le)
      apply Subgroup.commutator_mem_commutator _ ((U G).inv_mem v.property)
      rw [← commutatorElement_inv]
      exact (U G).inv_mem (bracket_mem w y⁻¹)
  exact h5.not_ge ((Subgroup.card_le_of_le hle).trans hN)

theorem bound (hend : series G 6 = ⊥)
    (hl : Nat.card (series G 1) = Nat.card (series G 2) * 4 ∨
      Nat.card (series G 2) = Nat.card (series G 3) * 4)
    (h3 : Nat.card (series G 3) = Nat.card (series G 4) * 2)
    (h4 : Nat.card (series G 4) = Nat.card (series G 5) * 2) :
    Nat.card (series G 5) ≤ 2 := by
  by_contra! h5
  apply impossible hend h3 h4 h5
  rcases hl with h1 | h2
  · apply abelian_of_second hend h1
    apply next_exp (by decide : 1 ≤ 3) hend
    intro u
    by_contra hu
    exact h5.not_ge (bound_of_square hend (by decide : 1 ≤ 3) h4 u hu)
  · exact abelian_of_large hend h3 h4 h5 (C_small hend h2)

end Gruppen2048.TwoSingles

namespace Gruppen2048

theorem two_singles (t : T) (h : layer t 1 = 2 ∨ layer t 2 = 2)
    (h3 : layer t 3 = 1) (h4 : layer t 4 = 1) : layer t 5 ≤ 1 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change layer (isoType a) 1 = 2 ∨ layer (isoType a) 2 = 2 at h
  change layer (isoType a) 3 = 1 at h3
  change layer (isoType a) 4 = 1 at h4
  let R := Carrier a ⧸ series (Carrier a) 6
  have hend : series R 6 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have he := LastPair.quotient_layer a (j := 1) (n := 6) (by decide)
  have hf := LastPair.quotient_layer a (j := 2) (n := 6) (by decide)
  have hg := LastPair.quotient_layer a (j := 3) (n := 6) (by decide)
  have hi := LastPair.quotient_layer a (j := 4) (n := 6) (by decide)
  have hj := LastPair.quotient_layer a (j := 5) (n := 6) le_rfl
  rw [h3, pow_one] at hg
  rw [h4, pow_one] at hi
  rw [hend, Subgroup.card_bot, one_mul] at hj
  have hb : Nat.card (series R 5) ≤ 2 ^ 1 := by
    apply TwoSingles.bound hend _ hg hi
    rcases h with h | h
    · rw [h] at he
      exact .inl he
    · rw [h] at hf
      exact .inr hf
  rw [hj] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
