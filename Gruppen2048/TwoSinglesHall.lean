module

public import Gruppen2048.TwoSinglesBase

/-!
# Hall-Witt für die drei Faktoren P₂, P₁ und G

Falls P₅ mindestens vier Elemente enthält, sei y mit [P₄,y] außerhalb
der von [P₂,P₂] aufgespannten Geraden gewählt. Die Elemente v von P₂
mit [v,y] in P₄ haben [v,P₁] in P₅. In der Folge liegen ihre Kommutatoren
mit G in P₄ und v zentralisiert P₂. Da die betrachteten v mindestens
die Hälfte von P₂ ausmachen, ist P₂ abelsch.
-/

@[expose] public section

namespace Gruppen2048.TwoSingles

open scoped commutatorElement
open LastPair ThirdSingle SingleGrowth

variable {G : Type} [Group G]

theorem hall {N : Subgroup G} [N.Normal] (a b c : G)
    (hu : ⁅⁅c⁻¹,a⁻¹⁆,b⁆ ∈ N) (hv : ⁅⁅b⁻¹,c⁆,a⁻¹⁆ ∈ N) : ⁅⁅a,b⁆,c⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have hh := congrArg q (conj_commutatorElement_left_commutatorElement_mul a⁻¹ b c)
  have he : q ⁅⁅c⁻¹,a⁻¹⁆,b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hu
  have hf : q ⁅⁅b⁻¹,c⁆,a⁻¹⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hv
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅⁅a,b⁆,c⁆ = 1
  simpa only [map_mul, map_one, inv_inv, he, hf, one_mul, mul_one, map_inv, mul_inv_cancel_right,
    mul_assoc, mul_inv_cancel, inv_mul_eq_one, eq_comm (a := q a), mul_eq_left, mul_eq_right] using hh

theorem rev_inv {N : Subgroup G} [N.Normal] {v w : G} (h : ⁅v,w⁆ ∈ N) : ⁅w⁻¹,v⁻¹⁆ ∈ N :=
  mem_relative.mp ((relative _ _).inv_mem (rel_symm ((relative N w).inv_mem (mem_relative.mpr h))))

theorem hall_first (hend : series G 6 = ⊥) (v : U G) (y : G)
    (hv : ⁅v.val,y⁆ ∈ series G 4) (w : series G 1) : ⁅⁅v.val,w.val⁆,y⁆ ∈ C G := by
  apply hall
  · rw [(comm_41 hend _ (rev_inv hv) _ w.property).commutator_eq]
    exact (C G).one_mem
  · exact Subgroup.commutator_mem_commutator
      (bracket_mem (i := 1) w⁻¹ y) ((U G).inv_mem v.property)

theorem hall_second (hend : series G 6 = ⊥) (v : U G)
    (hv : ∀ w : series G 1, ⁅v.val,w.val⁆ ∈ series G 5) (x : G) (w : series G 1) :
    ⁅⁅v.val,x⁆,w.val⁆ ∈ C G := by
  apply hall
  · have hc := ((series_succ_eq_bot_iff 5).mp hend).2 (rev_inv (hv w))
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc x).symm]
    exact (C G).one_mem
  · apply Subgroup.commutator_mem_commutator _ ((U G).inv_mem v.property)
    rw [← commutatorElement_inv]
    exact (U G).inv_mem (bracket_mem w x⁻¹)

theorem hall_third (hend : series G 6 = ⊥) (v : U G)
    (hv : ∀ w : series G 1, ⁅v.val,w.val⁆ ∈ series G 5)
    (hb : ∀ x : G, ⁅v.val,x⁆ ∈ series G 4) (u : G) (hu : u ∈ U G) :
    Commute v.val u := by
  have hle : U G ≤ Subgroup.centralizer ({v.val} : Set G) := by
    apply (generated (i := 1) _).mpr
    constructor
    · intro w
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      obtain ⟨hl,hc⟩ := (series_succ_eq_bot_iff 5).mp hend
      have hw : Commute w.val ⁅v.val,w.val⁆ := Subgroup.mem_center_iff.mp (hc (hv w)) w.val
      exact (commutatorElement_eq_one_iff_commute.mp
        ((hw.commutatorElement_pow_right 2).symm.trans (hl _ (hv w)))).symm
    · intro w x
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply commutatorElement_eq_one_iff_commute.mp
      apply (show ⁅⁅w.val,x⁆,v.val⁆ ∈ (⊥ : Subgroup G) → ⁅⁅w.val,x⁆,v.val⁆ = 1 from id)
      apply hall
      · have hh : ⁅v.val⁻¹,w.val⁻¹⁆ ∈ series G 5 := by
          rw [← commutatorElement_inv]
          exact (series G 5).inv_mem (rev_inv (hv w))
        have hc := ((series_succ_eq_bot_iff 5).mp hend).2 hh
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc x).symm
      · have hh : ⁅x⁻¹,v.val⁆ ∈ series G 4 := by
          rw [← commutatorElement_inv]
          exact (series G 4).inv_mem (hb x⁻¹)
        exact (comm_41 hend _ hh _ ((series G 1).inv_mem w.property)).commutator_eq
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hu)).symm

variable [Finite G]

theorem large_first (hend : series G 6 = ⊥)
    (h3 : Nat.card (series G 3) = Nat.card (series G 4) * 2)
    (h4 : Nat.card (series G 4) = Nat.card (series G 5) * 2)
    (h5 : 2 < Nat.card (series G 5))
    (t : series G 3) (ht : t.val ∉ series G 4) :
    series G 5 ≤ (firstBracket (i := 3) hend t).range := by
  have hs : ∀ u : series G 3, (u : G) ^ 2 ∈ series G 5 := by
    intro u
    by_contra hu
    exact h5.not_ge (bound_of_square (i := 3) hend (by decide) h4 u hu)
  obtain ⟨u,x,hx⟩ := choose_bracket h4 hs
  have he : series (G ⧸ series G 5) 5 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  let q := QuotientGroup.mk' (series G 5)
  have hm := mem_map_iff (G := G) (N := series G 5) (i := 3) (series_antitone (by decide : 3 ≤ 5))
  have hn := mem_map_iff (G := G) (N := series G 5) (i := 4) (series_antitone (by decide : 4 ≤ 5))
  let t' : series (G ⧸ series G 5) 3 := ⟨q t.val,(hm _).mpr t.property⟩
  have htx : ⁅t.val,x⁆ ∉ series G 5 := by
    intro h
    have hh : ⁅t'.val,q x⁆ = 1 := by
      change ⁅q t.val,q x⁆ = 1
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr h
    have hh' : ⁅q u.val,q x⁆ = 1 :=
      span (series_antitone (by decide : 3 ≤ 4))
        (quotient_index (i := 3) h3 (series_antitone (by decide : 4 ≤ 5)))
        (bracketLeft (i := 3) he (q x)) (bracket_trivial he (q x))
        t' (mt (hn _).mp ht) (N := ⊥) hh ⟨_,(hm _).mpr u.property⟩
    rw [← map_commutatorElement] at hh'
    exact hx ((QuotientGroup.eq_one_iff _).mp hh')
  exact from_first hend h4 (next_exp (by decide : 1 ≤ 3) hend hs) t x htx

theorem small_kernel (h3 : Nat.card (series G 3) = Nat.card (series G 4) * 2) (y : G) :
    Nat.card (U G) ≤ Nat.card ↥(U G ⊓ relative (series G 4) y) * 2 := by
  let q := QuotientGroup.mk' (series G 4)
  have he : series (G ⧸ series G 4) 4 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  let f : U G →* G ⧸ series G 4 := {
    toFun := fun v => ⁅q v.val,q y⁆
    map_one' := by simp
    map_mul' := fun u v => by
      have hm := mem_map_iff (G := G) (N := series G 4) (i := 2)
        (series_antitone (by decide : 2 ≤ 4))
      have hw := map_mul (bracketLeft (i := 2) he (q y))
        ⟨q u.val,(hm _).mpr u.property⟩ ⟨q v.val,(hm _).mpr v.property⟩
      rw [Subgroup.coe_mul, map_mul]
      exact hw
  }
  have hle : f.range ≤ series (G ⧸ series G 4) 3 := by
    rintro _ ⟨v,rfl⟩
    change ⁅q v.val,q y⁆ ∈ _
    rw [← map_commutatorElement]
    exact (mem_map_iff (series_antitone (by decide : 3 ≤ 4)) _).mpr (bracket_mem v y)
  have hc : Nat.card f.range ≤ 2 := by
    apply (Subgroup.card_le_of_le hle).trans
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := series G 4))
    rw [series_quotient_card_mul (series_antitone (by decide : 3 ≤ 4)), h3, Nat.mul_comm]
  have hk : f.ker.map (U G).subtype ≤ U G ⊓ relative (series G 4) y := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨v.property, mem_relative.mpr ?_⟩
    change ⁅q v.val,q y⁆ = 1 at hv
    rw [← map_commutatorElement] at hv
    exact (QuotientGroup.eq_one_iff _).mp hv
  have hh := Subgroup.card_le_of_le hk
  rw [Subgroup.card_map_of_injective (U G).subtype_injective] at hh
  exact (Subgroup.card_ker_mul_card_range f).symm.le.trans (Nat.mul_le_mul hh hc)

end Gruppen2048.TwoSingles
