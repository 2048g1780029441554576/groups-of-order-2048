module

public import Gruppen2048.SingleGrowth
public import Gruppen2048.DoubleTwo

/-!
# Kommutatoren im zweiten Reihenglied modulo P₆

Die Kommutatoren von P₂ liegen in P₅. Ist P₂/P₃ zweidimensional,
genügt dafür ein einziger Erzeuger. Ist stattdessen P₁/P₂ zweidimensional
und P₄ vom Exponenten zwei, so ist P₂ bereits abelsch.
-/

@[expose] public section

namespace Gruppen2048.TwoSingles

open scoped commutatorElement
open LastPair ThirdSingle SingleGrowth
open DoubleTwo (strict_double)

variable {G : Type} [Group G]

abbrev U (G : Type) [Group G] := series G 2
abbrev C (G : Type) [Group G] := ⁅U G, U G⁆

theorem C_sub : C G ≤ series G 5 := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  let N := series G 5
  let q := QuotientGroup.mk' N
  have hm := mem_map_iff (G := G) (N := N) (i := 2) (series_antitone (by decide : 2 ≤ 5))
  have hend := (series_quotient_eq_bot_iff N 5).mpr le_rfl
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅x,y⁆ = 1
  rw [map_commutatorElement]
  exact (comm_second (i := 2) hend ⟨_,(hm y).mpr hy⟩ _ ((hm x).mpr hx)).commutator_eq

theorem comm_23 (hend : series G 6 = ⊥) (v : U G) (w : G) (hw : w ∈ series G 3) :
    Commute v.val w := comm_second (i := 3) hend ⟨w,hw⟩ _ v.property

theorem comm_41 (hend : series G 6 = ⊥) (v : G) (hv : v ∈ series G 4)
    (w : G) (hw : w ∈ series G 1) : Commute v w :=
  commutatorElement_eq_one_iff_commute.mp (first_le_ker (i := 4) hend ⟨v,hv⟩ hw)

def relative (N : Subgroup G) [N.Normal] (a : G) : Subgroup G :=
  (Subgroup.centralizer {QuotientGroup.mk' N a}).comap (QuotientGroup.mk' N)

theorem mem_relative {N : Subgroup G} [N.Normal] {a b : G} :
    b ∈ relative N a ↔ ⁅b,a⁆ ∈ N := by
  rw [relative, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
    ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact QuotientGroup.eq_one_iff _

theorem rel_symm {N : Subgroup G} [N.Normal] {a b : G}
    (h : b ∈ relative N a) : a ∈ relative N b := by
  apply mem_relative.mpr
  rw [← commutatorElement_inv]
  exact N.inv_mem (mem_relative.mp h)

variable [Finite G]

theorem abelian_of_size {K : Subgroup G} (hK : K ≤ U G) (he : Nat.card (U G) ≤ Nat.card K * 2)
    (hc : ∀ v ∈ K, ∀ w ∈ U G, Commute v w) : C G = ⊥ := by
  apply eq_bot_iff.mpr
  apply Subgroup.commutator_le.mpr
  intro v hv w hw
  by_cases hk : v ∈ K
  · exact (hc v hk w hw).commutator_eq
  let M := U G ⊓ Subgroup.centralizer ({v} : Set G)
  have hl : K < M := by
    refine lt_of_le_not_ge (fun x hx => ⟨hK hx,Subgroup.mem_centralizer_singleton_iff.mpr
      (hc x hx v hv)⟩) ?_
    exact fun h => hk (h ⟨hv,Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl v)⟩)
  have hm : M = U G := Subgroup.eq_of_le_of_card_ge inf_le_left (he.trans (strict_double hl))
  have hw' : w ∈ M := hm.symm ▸ hw
  exact (Subgroup.mem_centralizer_singleton_iff.mp hw'.2).symm.commutator_eq

theorem abelian_of_second (hend : series G 6 = ⊥)
    (h1 : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hs : ∀ v : series G 4, v.val ^ 2 = 1) : C G = ⊥ := by
  apply abelian_of_size (DoubleTwo.A_sub G) (DoubleTwo.A_index h1)
  intro v hv w hw
  have hl : DoubleTwo.A G ≤ Subgroup.centralizer ({w} : Set G) := by
    apply sup_le
    · apply squares_le
      intro u
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply Commute.symm
      have hh := comm_first (i := 2) ⟨w,hw⟩ u.val u.property
      have hc : Commute u.val ⁅w,u.val⁆ := (comm_41 hend _ hh _ u.property).symm
      exact commutatorElement_eq_one_iff_commute.mp
        ((hc.commutatorElement_pow_right 2).symm.trans (hs ⟨_,hh⟩))
    · exact fun u hu => Subgroup.mem_centralizer_singleton_iff.mpr
        (comm_23 hend ⟨w,hw⟩ u hu).symm
  exact Subgroup.mem_centralizer_singleton_iff.mp (hl hv)

theorem C_small (hend : series G 6 = ⊥)
    (hf : Nat.card (series G 2) = Nat.card (series G 3) * 4) : Nat.card (C G) ≤ 2 := by
  by_cases ha : ∀ v ∈ U G, ∀ w ∈ U G, Commute v w
  · rw [abelian_of_size (K := U G) le_rfl (by omega) ha, Subgroup.card_bot]
    decide
  push Not at ha
  obtain ⟨a,ha,b,hb,hne⟩ := ha
  have h3 : series G 3 ≤ U G := series_antitone (by decide : 2 ≤ 3)
  have pair (M : Subgroup G) (hM : series G 3 ≤ M) (hA : a ∈ M) (hB : b ∈ M) :
      U G ≤ M := by
    let R := U G ⊓ M
    let L := R ⊓ Subgroup.centralizer ({a} : Set G)
    have hL : series G 3 < L := by
      refine lt_of_le_not_ge (fun u hu => ⟨⟨h3 hu,hM hu⟩,Subgroup.mem_centralizer_singleton_iff.mpr
        (comm_23 hend ⟨a,ha⟩ u hu).symm⟩) ?_
      intro h
      have h' : a ∈ series G 3 := h ⟨⟨ha,hA⟩,
        Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl a)⟩
      exact hne (comm_23 hend ⟨b,hb⟩ a h').symm
    have hR : L < R := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      exact hne (Subgroup.mem_centralizer_singleton_iff.mp (h ⟨hb,hB⟩).2).symm
    have hh := strict_double hL
    have hj := strict_double hR
    have ht : R = U G := Subgroup.eq_of_le_of_card_ge inf_le_left (by unfold U; omega)
    exact ht.ge.trans inf_le_right
  let N := Subgroup.zpowers ⁅a,b⁆
  have hn : N ≤ series G 5 := Subgroup.zpowers_le.mpr (C_sub
    (Subgroup.commutator_mem_commutator ha hb))
  let : N.Normal := Subgroup.normal_of_le_center
    (hn.trans ((series_succ_eq_bot_iff 5).mp hend).2)
  have hM (x : G) (hx : x ∈ U G) : series G 3 ≤ relative N x := by
    intro w hw
    apply mem_relative.mpr
    rw [(comm_23 hend ⟨x,hx⟩ w hw).symm.commutator_eq]
    exact N.one_mem
  have hAB : a ∈ relative N b := mem_relative.mpr (Subgroup.mem_zpowers _)
  have hself (x : G) : x ∈ relative N x :=
    mem_relative.mpr (by rw [commutatorElement_self]; exact N.one_mem)
  have hA := pair _ (hM a ha) (hself a) (rel_symm hAB)
  have hB := pair _ (hM b hb) hAB (hself b)
  have hle : C G ≤ N := by
    apply Subgroup.commutator_le.mpr
    exact fun x hx y hy => mem_relative.mp (pair _ (hM y hy)
      (rel_symm (hA hy)) (rel_symm (hB hy)) hx)
  refine (Subgroup.card_le_of_le hle).trans ?_
  rw [Nat.card_zpowers]
  exact orderOf_le_of_pow_eq_one (by decide : 0 < 2)
    (((series_succ_eq_bot_iff 5).mp hend).1 _ (hn (Subgroup.mem_zpowers _)))

end Gruppen2048.TwoSingles
