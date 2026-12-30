module

public import Gruppen2048.ThirdSingleTail

/-!
# Schranke nach einer eindimensionalen Schicht

Erreicht ein Quadrat die Schicht, folgt die Schranke eins direkt.
Andernfalls wird Pᵢ/Pᵢ₊₁ von einem [v,y] erzeugt. Modulo Pᵢ₊₂ genügt dann
ein einzelnes Bild [v,P₁] für das gesamte Glied Pᵢ₊₁. Für die spätere
Anwendung bleiben die Aussagen über alle möglichen Erzeuger erhalten.
-/

@[expose] public section

namespace Gruppen2048.SingleGrowth

open LastPair ThirdSingle
open scoped commutatorElement

variable {G : Type} [Group G] {i : ℕ}

theorem next_exp (hi : 1 ≤ i) (hend : series G (i+3) = ⊥)
    (hs : ∀ u : series G i, (u : G) ^ 2 ∈ series G (i+2)) :
    ∀ v : series G (i+1), (v : G) ^ 2 = 1 := by
  let f := squareHom (i := i+1) hend (by omega)
  let N := f.ker.map (series G (i+1)).subtype
  obtain ⟨hl,hc⟩ := (series_succ_eq_bot_iff (i+2)).mp hend
  have hn : series G (i+1) ≤ N := by
    apply (generated (i := i) N).mpr
    constructor
    · intro u
      exact ⟨⟨_,square_mem u⟩,hl _ (hs u),rfl⟩
    · intro u x
      have hh : ⁅u.val,x⁆ ^ 2 = 1 := by
        rw [← bracket_square hend hi u]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp
          (hc (hs u)) x).symm
      exact ⟨⟨_,bracket_mem u x⟩,hh,rfl⟩
  intro v
  obtain ⟨w,hw,he⟩ := hn v.property
  have hv : w = v := Subtype.ext he
  subst w
  exact hw

/-- Der Kommutator mit einem Element von Pᵢ ist auf P₁ multiplikativ,
falls Pᵢ₊₃ trivial ist. -/
def firstBracket (hend : series G (i+3) = ⊥) (v : series G i) : series G 1 →* G where
  toFun w := ⁅v.val,w.val⁆
  map_one' := commutatorElement_one_right _
  map_mul' w z := by
    have hc := Subgroup.mem_center_iff.mp (((series_succ_eq_bot_iff (i+2)).mp hend).2
      (comm_first v z.val z.property)) w.val
    rw [Subgroup.coe_mul, commutatorElement_mul_right_eq_mul_conj, mul_assoc _ w.val, hc,
      ← mul_assoc, mul_inv_cancel_right]

theorem first_ker (hend : series G (i+3) = ⊥) (v : series G i)
    (w : series G 1) (hw : w.val ∈ series G 2) : firstBracket hend v w = 1 :=
  (comm_second hend v w.val hw).symm.commutator_eq

theorem right_twice {u z : G} (h : ⁅u,z⁆ ^ 2 = 1) :
    ⁅u,z ^ 2⁆ = ⁅⁅u,z⁆,z⁆ := by
  have hh : ⁅u,z⁆⁻¹ = ⁅u,z⁆ := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, h])
  rw [sq z, commutatorElement_mul_right_eq_mul_conj, commutatorElement_def ⁅u,z⁆ z, hh]

variable [Finite G]

theorem choose_bracket (he : Nat.card (series G (i+1)) = Nat.card (series G (i+2)) * 2)
    (hs : ∀ u : series G i, (u : G) ^ 2 ∈ series G (i+2)) :
    ∃ (v : series G i) (y : G), ⁅v.val,y⁆ ∉ series G (i+2) := by
  by_contra! h
  have hle := (generated (i := i) (series G (i+2))).mpr ⟨hs,h⟩
  have hc := Subgroup.card_le_of_le hle
  have hp := Nat.card_pos (α := series G (i+2))
  omega

theorem active (hend : series G (i+3) = ⊥)
    (he : Nat.card (series G (i+1)) = Nat.card (series G (i+2)) * 2)
    (hex : ∀ u : series G (i+1), u.val ^ 2 = 1)
    (t : series G (i+1)) (ht : t.val ∉ series G (i+2)) :
    series G (i+2) ≤ (bracketRight hend t).range := by
  let N := (bracketRight hend t).range
  apply (generated (i := i+1) N).mpr
  refine ⟨fun u => by rw [hex u]; exact N.one_mem, ?_⟩
  intro u z
  exact span (series_antitone (Nat.le_succ (i+1))) he (bracketLeft hend z)
    (bracket_trivial hend z) t ht (N := N) ⟨z,rfl⟩ u

theorem from_first (hend : series G (i+3) = ⊥)
    (he : Nat.card (series G (i+1)) = Nat.card (series G (i+2)) * 2)
    (hex : ∀ u : series G (i+1), u.val ^ 2 = 1)
    (v : series G i) (y : G) (hy : ⁅v.val,y⁆ ∉ series G (i+2)) :
    series G (i+2) ≤ (firstBracket hend v).range := by
  let N := (firstBracket hend v).range
  have good (z : G) (hz : ⁅v.val,z⁆ ∉ series G (i+2)) (u : series G (i+1)) :
      ⁅u.val,z⁆ ∈ N := by
    have h : ⁅⁅v.val,z⁆,z⁆ ∈ N := by
      rw [← right_twice (hex ⟨_,bracket_mem v z⟩)]
      exact ⟨⟨z ^ 2,pow_mem_series z 1⟩,rfl⟩
    exact span (series_antitone (Nat.le_succ (i+1))) he (bracketLeft hend z)
      (bracket_trivial hend z) ⟨_,bracket_mem v z⟩ hz h u
  apply (generated (i := i+1) N).mpr
  refine ⟨fun u => by rw [hex u]; exact N.one_mem, ?_⟩
  intro u z
  by_cases hz : ⁅v.val,z⁆ ∈ series G (i+2)
  · have hyz : ⁅v.val,y*z⁆ ∉ series G (i+2) := by
      have hc := ((series_succ_eq_bot_iff (i+2)).mp hend).2
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ y,
        Subgroup.mem_center_iff.mp (hc hz) y, ← mul_assoc, mul_inv_cancel_right,
        (series G (i+2)).mul_mem_cancel_right hz]
      exact hy
    have hh : bracketRight hend u (y*z) ∈ N := good (y*z) hyz u
    rw [map_mul, N.mul_mem_cancel_left (show bracketRight hend u y ∈ N from good y hy u)] at hh
    exact hh
  · exact good z hz u

theorem bound {d e : ℕ} (hi : 1 ≤ i) (hend : series G (i+3) = ⊥)
    (he : Nat.card (series G (i+1)) = Nat.card (series G (i+2)) * 2)
    (hd : Nat.card G = Nat.card (series G 1) * 2 ^ d)
    (hf : Nat.card (series G 1) = Nat.card (series G 2) * 2 ^ e)
    (hd' : 1 ≤ d) (he' : 1 ≤ e) :
    Nat.card (series G (i+2)) ≤ 2 ^ min d e := by
  by_cases hs : ∀ u : series G i, (u : G) ^ 2 ∈ series G (i+2)
  · obtain ⟨v,y,hy⟩ := choose_bracket he hs
    have hex := next_exp hi hend hs
    let t : series G (i+1) := ⟨_,bracket_mem v y⟩
    have hb : Nat.card (series G (i+2)) ≤ 2 ^ d := by
      refine (Subgroup.card_le_of_le (active hend he hex t hy)).trans ?_
      apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := series G 1))
      exact (Nat.mul_le_mul_right _ (Subgroup.card_le_of_le (first_le_ker hend t))).trans_eq
        ((Subgroup.card_ker_mul_card_range _).trans hd)
    have hc : Nat.card (series G (i+2)) ≤ 2 ^ e :=
      (Subgroup.card_le_of_le (from_first hend he hex v y hy)).trans
        (image_bound (series_antitone (by decide : 1 ≤ 2)) hf _ (first_ker hend v))
    rcases le_total d e with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · push Not at hs
    obtain ⟨u,hu⟩ := hs
    apply (bound_of_square hend hi he u hu).trans
    exact Nat.le_self_pow (by omega : min d e ≠ 0) _

end Gruppen2048.SingleGrowth

namespace Gruppen2048

theorem single_growth (t : T) (i : ℕ) (hi : 2 ≤ i) (h : layer t i = 1) :
    layer t (i+1) ≤ min (layer t 0) (layer t 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 j] at h ⊢
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change layer (isoType a) (j+2) = 1 at h
  let R := Carrier a ⧸ series (Carrier a) (j+4)
  have hend : series R (j+4) = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have hd := LastPair.quotient_layer a (j := 0) (n := j+4) (by omega)
  have he := LastPair.quotient_layer a (j := 1) (n := j+4) (by omega)
  have hf := LastPair.quotient_layer a (j := j+2) (n := j+4) (by omega)
  have hg := LastPair.quotient_layer a (j := j+3) (n := j+4) le_rfl
  rw [series_zero, Subgroup.card_top] at hd
  rw [h, pow_one] at hf
  rw [hend, Subgroup.card_bot, one_mul] at hg
  have hh : j+2 < height (isoType a) := by
    by_contra! hh
    rw [layer, (height_le_iff _ _).mp hh, Nat.zero_sub] at h
    contradiction
  have hp (k : ℕ) (hk : k < height (isoType a)) : 1 ≤ layer (isoType a) k :=
    Nat.sub_pos_of_lt (weight_strict _ _ hk)
  have hb := SingleGrowth.bound (i := j+1) (by omega) hend hf hd he
    (hp 0 (by omega)) (hp 1 (by omega))
  rw [hg] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
