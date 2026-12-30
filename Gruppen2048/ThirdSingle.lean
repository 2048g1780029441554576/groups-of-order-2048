module

public import Gruppen2048.LastPair

/-!
# Auf eine eindimensionale dritte Schicht folgt höchstens eine Dimension

Wir arbeiten modulo P₄. Jedes Element außerhalb P₃ erzeugt P₂ modulo P₃,
sobald der Index zwei ist. Liegt dort ein Quadrat aus P₁, so liegen alle
Erzeuger von P₃ schon im Bild der Quadratabbildung auf P₂.

Andernfalls betrachten wir einen Erzeuger [y²,x] von P₂ modulo P₃. Die
Quadrate in P₂ sind dann trivial. Für [y²,z] außerhalb P₃ genügt die
Identität [[y²,z],z] = [y²,z²] = [[z²,y],y]⁻¹, um sämtliche Kommutatoren
[P₂,z] in das Bild von [−,y] auf P₂ zu zwingen. Die übrigen z behandelt
man mithilfe von xz und x. Beide möglichen Bilder haben höchstens Ordnung
zwei.
-/

@[expose] public section

namespace Gruppen2048
namespace ThirdSingle

open scoped commutatorElement
open LastPair

variable {G : Type} [Group G] {i : ℕ}

theorem square_mem (u : series G i) : (u : G) ^ 2 ∈ series G (i+1) :=
  (generated (i := i) _).mp le_rfl |>.1 u

/-- Das vorletzte Glied zentralisiert P₁. Für u in Pᵢ mit i ≥ 1
gilt deshalb die gewöhnliche Potenzformel für [u²,x]. -/
theorem bracket_square (hend : series G (i+3) = ⊥) (hi : 1 ≤ i)
    (u : series G i) (x : G) : ⁅(u : G) ^ 2,x⁆ = ⁅(u : G),x⁆ ^ 2 := by
  let c : series G (i+1) := ⟨_,bracket_mem u x⟩
  have hc : Commute (c : G) (u : G) :=
    commutatorElement_eq_one_iff_commute.mp
      (first_le_ker hend c (series_antitone hi u.property))
  exact (hc.symm.commutatorElement_pow_left 2).symm

variable [Finite G]

/-- Bei Index zwei reicht ein Element außerhalb des Kerns der Projektion
auf den Quotienten, um das Bild jedes dort definierten Homomorphismus
zu kontrollieren. -/
theorem span {A B : Subgroup G} (hBA : B ≤ A) (he : Nat.card A = Nat.card B * 2)
    (f : A →* G) (hf : ∀ u : A, (u : G) ∈ B → f u = 1)
    (t : A) (ht : (t : G) ∉ B) {N : Subgroup G} (htN : f t ∈ N) :
    ∀ u : A, f u ∈ N := by
  let M := N.comap f
  let K := B.subgroupOf A
  have hlt : K < M := by
    refine lt_of_le_not_ge (fun u hu => ?_) (fun h => ht (h htN))
    rw [Subgroup.mem_comap, hf u hu]
    exact N.one_mem
  have hK : Nat.card K = Nat.card B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBA).toEquiv
  have hc := Subgroup.card_lt_of_lt hlt
  obtain ⟨k,hk⟩ := Subgroup.card_dvd_of_le hlt.le
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    have hu := Nat.mul_le_mul_left (Nat.card K) (show k ≤ 1 by omega)
    rw [← hk, mul_one] at hu
    omega
  have hm := Nat.mul_le_mul_left (Nat.card K) hk2
  rw [← hk, hK, ← he] at hm
  exact (Subgroup.eq_top_iff' _).mp (M.eq_top_of_le_card hm)

/-- Dieser Fall gilt auch für spätere Schichten. -/
theorem bound_of_square (hend : series G (i+3) = ⊥) (hi : 1 ≤ i)
    (he : Nat.card (series G (i+1)) = Nat.card (series G (i+2)) * 2)
    (u : series G i) (hu : (u : G) ^ 2 ∉ series G (i+2)) :
    Nat.card (series G (i+2)) ≤ 2 := by
  let S := (squareHom (i := i+1) hend (by omega)).range
  have hle : series G (i+2) ≤ series G (i+1) := series_antitone (Nat.le_succ (i+1))
  have hs : Nat.card S ≤ 2 :=
    image_bound hle he _ (square_trivial (i := i+1) hend (by omega))
  refine (Subgroup.card_le_of_le ((generated (i := i+1) S).mpr ⟨fun v => ⟨v,rfl⟩, ?_⟩)).trans hs
  intro v x
  have ht : ⁅(u : G) ^ 2,x⁆ ∈ S := by
    rw [bracket_square hend hi u]
    exact ⟨⟨_,bracket_mem u x⟩,rfl⟩
  exact span hle he (bracketLeft hend x) (bracket_trivial hend x)
    ⟨_,square_mem u⟩ hu ht v

theorem find_bracket (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hs : ∀ u : series G 1, (u : G) ^ 2 ∈ series G 3) :
    ∃ y x : G, ⁅y ^ 2,x⁆ ∉ series G 3 := by
  by_contra! h
  let N := series G 3
  let q := QuotientGroup.mk' N
  have hz : series (G ⧸ N) 1 ≤ Subgroup.center (G ⧸ N) := by
    rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,rfl⟩
    refine Subgroup.mem_center_iff.mpr (fun x => ?_)
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N x
    symm
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_pow, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h u v)
  have hle : series G 2 ≤ N := by
    apply (series_quotient_eq_bot_iff N 2).mp
    apply (series_succ_eq_bot_iff 1).mpr
    refine ⟨?_,hz⟩
    rw [← series_map q (QuotientGroup.mk'_surjective N)]
    rintro _ ⟨u,hu,rfl⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hs ⟨u,hu⟩)
  have hc : Nat.card (series G 2) ≤ Nat.card (series G 3) := Subgroup.card_le_of_le hle
  have hp := Nat.card_pos (α := series G 3)
  omega

omit [Finite G] in
theorem bracket_twice (hs : ∀ u : series G 2, (u : G) ^ 2 = 1) (y z : G) :
    ⁅y ^ 2,z ^ 2⁆ = ⁅⁅y ^ 2,z⁆,z⁆ := by
  have hh : ⁅y ^ 2,z⁆⁻¹ = ⁅y ^ 2,z⁆ := inv_eq_iff_mul_eq_one.mpr (by
    rw [← sq]
    exact hs ⟨_,bracket_mem (i := 1) ⟨_,pow_mem_series y 1⟩ z⟩)
  rw [sq z, commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_def ⁅y ^ 2,z⁆ z, hh]

private theorem bound_of_bracket (hend : series G 4 = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hs : ∀ u : series G 1, (u : G) ^ 2 ∈ series G 3)
    (y x : G) (hx : ⁅y ^ 2,x⁆ ∉ series G 3) : Nat.card (series G 3) ≤ 2 := by
  have hle : series G 3 ≤ series G 2 := series_antitone (by decide : 2 ≤ 3)
  have hc := ((series_succ_eq_bot_iff 3).mp hend).2
  have ht (w z : G) : ⁅w ^ 2,z⁆ ∈ series G 2 :=
    bracket_mem (i := 1) ⟨_,pow_mem_series w 1⟩ z
  have hsq : ∀ u : series G 2, (u : G) ^ 2 = 1 := by
    have hh : ⁅y ^ 2,x⁆ ^ 2 = 1 := by
      refine (bracket_square (i := 1) hend le_rfl ⟨_,pow_mem_series y 1⟩ x).symm.trans ?_
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (hc (hs ⟨_,pow_mem_series y 1⟩)) x).symm
    exact span hle he (squareHom (i := 2) hend (by decide))
      (square_trivial (i := 2) hend (by decide)) ⟨_,ht y x⟩ hx (N := ⊥) hh
  let N := (bracketLeft (i := 2) hend y).range
  have hN : Nat.card N ≤ 2 := image_bound hle he _ (bracket_trivial hend y)
  have aux (z : G) (hz : ⁅y ^ 2,z⁆ ∉ series G 3) (v : series G 2) : ⁅v.val,z⁆ ∈ N := by
    have hh : ⁅⁅y ^ 2,z⁆,z⁆ ∈ N := by
      rw [← bracket_twice hsq, ← commutatorElement_inv, bracket_twice hsq]
      exact N.inv_mem ⟨⟨_,ht z y⟩,rfl⟩
    exact span hle he (bracketLeft (i := 2) hend z) (bracket_trivial hend z)
      ⟨_,ht y z⟩ hz hh v
  refine (Subgroup.card_le_of_le ((generated (i := 2) N).mpr ⟨?_, ?_⟩)).trans hN
  · intro v
    rw [hsq v]
    exact N.one_mem
  intro v z
  by_cases hz : ⁅y ^ 2,z⁆ ∈ series G 3
  · have hxz : ⁅y ^ 2,x*z⁆ ∉ series G 3 := by
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ x,
        Subgroup.mem_center_iff.mp (hc hz) x, ← mul_assoc, mul_inv_cancel_right,
        (series G 3).mul_mem_cancel_right hz]
      exact hx
    have hm : bracketRight hend v (x*z) ∈ N := aux (x*z) hxz v
    rw [map_mul, N.mul_mem_cancel_left (show bracketRight hend v x ∈ N from aux x hx v)] at hm
    exact hm
  · exact aux z hz v

theorem third_card (hend : series G 4 = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2) :
    Nat.card (series G 3) ≤ 2 := by
  by_cases hs : ∀ u : series G 1, (u : G) ^ 2 ∈ series G 3
  · obtain ⟨y,x,hx⟩ := find_bracket he hs
    exact bound_of_bracket hend he hs y x hx
  · push Not at hs
    obtain ⟨u,hu⟩ := hs
    exact bound_of_square hend le_rfl he u hu

end ThirdSingle

/-- Hat die dritte Schicht Dimension eins, so hat die vierte höchstens
Dimension eins. -/
theorem third_single (t : T) (h : layer t 2 = 1) : layer t 3 ≤ 1 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change layer (isoType a) 2 = 1 at h
  let R := Carrier a ⧸ series (Carrier a) 4
  have hend : series R 4 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have he := LastPair.quotient_layer a (j := 2) (n := 4) (by decide)
  rw [h, pow_one] at he
  have hl := LastPair.quotient_layer a (j := 3) (n := 4) le_rfl
  rw [hend, Subgroup.card_bot, one_mul] at hl
  have hb : Nat.card (series R 3) ≤ 2 ^ 1 := ThirdSingle.third_card hend he
  rw [hl] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
