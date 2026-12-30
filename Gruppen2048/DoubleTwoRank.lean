module

public import Gruppen2048.DoubleTwo

/-!
# Zweidimensionale erste und dritte Schicht

Der verbleibende Fall hat P₁² ≤ P₃. Dann ist P₂ modulo P₄ elementarabelsch.
Ein Paar mit [x²,y] außerhalb P₃ erzeugt G modulo P₁. Die beiden Bilder
[P₂,x] und [P₂,y] haben je höchstens Dimension zwei. Der gemeinsame
Beitrag [x²,y²] sorgt dafür, dass das zweite Bild modulo dem ersten
höchstens eindimensional ist.
-/

@[expose] public section

namespace Gruppen2048.DoubleTwo

open scoped commutatorElement
open LastPair ThirdSingle

variable {G : Type} [Group G]

private theorem elementary_second (hend : series G 4 = ⊥) (ha : A G ≤ series G 3) :
    ∀ u : series G 2, u.val ^ 2 = 1 := by
  let f := squareHom (i := 2) hend (by decide)
  let N := f.ker.map (series G 2).subtype
  obtain ⟨hl,hc⟩ := (series_succ_eq_bot_iff 3).mp hend
  have hn : series G 2 ≤ N := by
    apply (generated (i := 1) N).mpr
    constructor
    · intro u
      exact ⟨⟨_,square_mem u⟩,hl _ (ha (square_in_A u)),rfl⟩
    · intro u x
      have hh : ⁅u.val,x⁆ ^ 2 = 1 := by
        rw [← bracket_square (i := 1) hend le_rfl u]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp
          (hc (ha (square_in_A u))) x).symm
      exact ⟨⟨_,bracket_mem u x⟩,hh,rfl⟩
  intro v
  obtain ⟨w,hw,he⟩ := hn v.property
  have hv : w = v := Subtype.ext he
  subst w
  exact hw

variable [Finite G]

theorem pair_generates (hd : Nat.card G = Nat.card (series G 1) * 4)
    (x y : G) (hxy : ⁅x ^ 2,y⁆ ∉ series G 3) (N : Subgroup G)
    (hN : series G 1 ≤ N) (hx : x ∈ N) (hy : y ∈ N) : N = ⊤ := by
  let q := QuotientGroup.mk' (series G 3)
  let K := N ⊓ (Subgroup.centralizer {q (x ^ 2)}).comap q
  have hk (z : G) : z ∈ K ↔ z ∈ N ∧ ⁅x ^ 2,z⁆ ∈ series G 3 := by
    rw [show K = _ from rfl, Subgroup.mem_inf, Subgroup.mem_comap,
      Subgroup.mem_centralizer_singleton_iff, Commute.symm_iff,
      ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact and_congr_right (fun _ => QuotientGroup.eq_one_iff _)
  have h1 : series G 1 < K := by
    apply lt_of_le_not_ge
    · exact fun z hz => (hk z).mpr ⟨hN hz, comm_first (i := 1) ⟨_,pow_mem_series x 1⟩ z hz⟩
    · intro h
      have hx' := h ((hk x).mpr ⟨hx,by
        rw [((Commute.refl x).pow_left 2).commutator_eq]
        exact (series G 3).one_mem⟩)
      exact hxy (bracket_mem (i := 2) ⟨_,square_mem (i := 1) ⟨_,hx'⟩⟩ y)
  have h2 : K < N := lt_of_le_not_ge inf_le_left (fun h => hxy ((hk y).mp (h hy)).2)
  apply N.eq_top_of_le_card
  have h3 := strict_double h1
  have h4 := strict_double h2
  omega

private theorem elementary_rank_two (hend : series G 4 = ⊥)
    (hd : Nat.card G = Nat.card (series G 1) * 4)
    (h2 : Nat.card (series G 2) = Nat.card (series G 3) * 4)
    (ha : A G ≤ series G 3) : Nat.card (series G 3) ≤ 8 := by
  have hn : ¬series G 2 ≤ A G := by
    intro h
    have hh := Subgroup.card_le_of_le (h.trans ha)
    have hp := Nat.card_pos (α := series G 3)
    omega
  obtain ⟨x,y,h⟩ := bracket_out hn
  have hxy : ⁅x ^ 2,y⁆ ∉ series G 3 := fun j => h (Subgroup.mem_sup_right j)
  have hs := elementary_second hend ha
  have h32 : series G 3 ≤ series G 2 := series_antitone (by decide : 2 ≤ 3)
  let X := (bracketLeft (i := 2) hend x).range
  have hX : Nat.card X ≤ 4 := image_bound h32 h2 _ (bracket_trivial hend x)
  have hx3 : X ≤ series G 3 := by
    rintro _ ⟨u,rfl⟩
    exact bracket_mem u x
  let : X.Normal := Subgroup.normal_of_le_center
    (hx3.trans ((series_succ_eq_bot_iff 3).mp hend).2)
  let q := QuotientGroup.mk' X
  let f := q.comp (bracketLeft (i := 2) hend y)
  let K := (series G 3).subgroupOf (series G 2)
  have hK : Nat.card K = Nat.card (series G 3) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h32).toEquiv
  have hlt : K < f.ker := by
    apply lt_of_le_not_ge
    · intro u hu
      change q (bracketLeft hend y u) = 1
      rw [bracket_trivial hend y u hu, map_one]
    · intro j
      apply hxy
      apply j (x := ⟨_,square_bracket x y⟩)
      change q ⁅⁅x ^ 2,y⁆,y⁆ = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [← bracket_twice hs, ← commutatorElement_inv, bracket_twice hs]
      exact X.inv_mem ⟨⟨_,square_bracket y x⟩,rfl⟩
  have hf : Nat.card f.range ≤ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := f.ker))
    rw [Subgroup.card_ker_mul_card_range f]
    have h' := strict_double hlt
    omega
  have hg : (series G 3).map q ≤ f.range := by
    rw [Subgroup.map_le_iff_le_comap]
    apply (generated (i := 2) _).mpr
    refine ⟨fun u => by rw [hs u]; exact (f.range.comap q).one_mem, ?_⟩
    intro u z
    let N := (f.range.comap q).comap (bracketRight (i := 2) hend u)
    have hN : series G 1 ≤ N := (first_le_ker hend u).trans (by
      intro a ha
      rw [show N = _ from rfl, Subgroup.mem_comap, show bracketRight hend u a = 1 from ha]
      exact (f.range.comap q).one_mem)
    have hx : x ∈ N := by
      change q ⁅u.val,x⁆ ∈ f.range
      rw [show q ⁅u.val,x⁆ = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩]
      exact f.range.one_mem
    have hy : y ∈ N := show q ⁅u.val,y⁆ ∈ f.range from ⟨u,rfl⟩
    exact (Subgroup.eq_top_iff' _).mp (pair_generates hd x y hxy N hN hx hy) z
  rw [← series_quotient_card_mul hx3, ← series_map q (QuotientGroup.mk'_surjective X)]
  exact Nat.mul_le_mul ((Subgroup.card_le_of_le hg).trans hf) hX

theorem rank_two_bound (hend : series G 4 = ⊥)
    (hd : Nat.card G = Nat.card (series G 1) * 4)
    (h2 : Nat.card (series G 2) = Nat.card (series G 3) * 4) :
    Nat.card (series G 3) ≤ 8 := by
  by_cases ha : A G ≤ series G 3
  · exact elementary_rank_two hend hd h2 ha
  have hs := strict_double (lt_of_le_not_ge (show series G 3 ≤ A G from le_sup_right) ha)
  exact (fourth_bound hend (by omega) h2).trans (by decide)

end Gruppen2048.DoubleTwo

namespace Gruppen2048

theorem rank_two_fourth (t : T) (h0 : layer t 0 = 2) (h2 : layer t 2 = 2) :
    layer t 3 ≤ 3 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change layer (isoType a) 0 = 2 at h0
  change layer (isoType a) 2 = 2 at h2
  let R := Carrier a ⧸ series (Carrier a) 4
  have hend : series R 4 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have he := LastPair.quotient_layer a (j := 0) (n := 4) (by decide)
  have hf := LastPair.quotient_layer a (j := 2) (n := 4) (by decide)
  have hg := LastPair.quotient_layer a (j := 3) (n := 4) le_rfl
  rw [series_zero, Subgroup.card_top, h0] at he
  rw [h2] at hf
  rw [hend, Subgroup.card_bot, one_mul] at hg
  have hb : Nat.card (series R 3) ≤ 2 ^ 3 := DoubleTwo.rank_two_bound hend he hf
  rw [hg] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
