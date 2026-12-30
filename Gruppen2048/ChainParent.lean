module

public import Gruppen2048.ChainSeries
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Die Elterngruppe als Faserprodukt

Ω besteht aus den Elementen der Frattinigruppe vom Quadrat eins. Ω ∩ P₂ hat
höchstens zwei Elemente und enthält [Ω,G]. Modulo Ω ∩ P₂ liegt G im Produkt aus
G/Ω, dessen Frattinigruppe zyklisch ist, und dem Quotienten G/P₂ der Klasse zwei.
-/

@[expose] public section

namespace Gruppen2048.Chain

open scoped commutatorElement
open LastPair ThirdSingle

variable {G : Type} [Group G]

/-- Elemente der Frattinigruppe vom Quadrat eins. -/
def omega (h : Tail G) : Subgroup G where
  carrier := {n | n ∈ series G 1 ∧ n ^ 2 = 1}
  one_mem' := ⟨one_mem _,one_pow _⟩
  mul_mem' := fun ⟨ha,ha'⟩ ⟨hb,hb'⟩ =>
    ⟨mul_mem ha hb,by rw [(h.commutative ha hb).mul_pow,ha',hb',one_mul]⟩
  inv_mem' := fun ⟨ha,ha'⟩ => ⟨inv_mem ha,by rw [inv_pow,ha',inv_one]⟩

theorem mem_omega (h : Tail G) {n : G} : n ∈ omega h ↔ n ∈ series G 1 ∧ n^2 = 1 := Iff.rfl

instance omega_normal (h : Tail G) : (omega h).Normal where
  conj_mem n hn g := ⟨(inferInstance : (series G 1).Normal).conj_mem n hn.1 g,by
    rw [conj_pow,hn.2,mul_one,mul_inv_cancel]⟩

theorem omega_bracket (h : Tail G) {n : G} (hn : n ∈ omega h) (g : G) :
    ⁅n,g⁆ ∈ omega h ⊓ series G 2 := by
  obtain ⟨ha,hb,_⟩ := h.involution hn.1 hn.2 g
  exact ⟨⟨series_antitone (by decide : 1 ≤ 3) ha,hb⟩,series_antitone (by decide : 2 ≤ 3) ha⟩

theorem omega_meet_card [Finite G] (h : Tail G) :
    Nat.card ↥(omega h ⊓ series G 2) ≤ 2 := by
  classical
  obtain ⟨x,hx⟩ := h.exists_root
  have hc : IsCyclic (series G 2) := by rw [h.second_eq hx]; infer_instance
  have := Fintype.ofFinite (series G 2)
  have hle := IsCyclic.card_pow_eq_one_le (α := series G 2) (n := 2) (by decide)
  have hcard : Nat.card {a : series G 2 // a^2 = 1} ≤ 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact hle
  refine le_trans ?_ hcard
  exact Nat.card_le_card_of_injective
    (fun u : ↥(omega h ⊓ series G 2) =>
      (⟨⟨u.1,u.2.2⟩,Subtype.ext u.2.1.2⟩ : {a : series G 2 // a^2 = 1}))
    fun a b he => Subtype.ext (congrArg (fun z => (z.1.1 : G)) he)

/-- Die Frattinigruppe von G/Ω ist zyklisch. -/
theorem omega_quotient_cyclic (h : Tail G) : IsCyclic (series (G ⧸ omega h) 1) := by
  obtain ⟨x,hx⟩ := h.exists_root
  have : series (G ⧸ omega h) 1 = Subgroup.zpowers (QuotientGroup.mk' (omega h) (x^2)) := by
    rw [← series_map (QuotientGroup.mk' (omega h)) (QuotientGroup.mk'_surjective _)]
    apply le_antisymm
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨n,hn,k,hs,rfl⟩ := h.split hx hp
      refine Subgroup.mem_zpowers_iff.mpr ⟨k,?_⟩
      rw [map_mul,map_zpow,show QuotientGroup.mk' (omega h) n = 1 from
        (QuotientGroup.eq_one_iff _).mpr ⟨hn,hs⟩,one_mul]
    · exact Subgroup.zpowers_le.mpr ⟨_,pow_mem_series x 1,rfl⟩
  rw [this]; infer_instance

/-- Die Zerlegung: Der Kern von G → G/Ω × G/P₂ ist die Gruppe Ω ∩ P₂. -/
theorem split_kernel (h : Tail G) :
    ((QuotientGroup.mk' (omega h)).prod (QuotientGroup.mk' (series G 2))).ker =
      omega h ⊓ series G 2 := by
  rw [MonoidHom.ker_prod,QuotientGroup.ker_mk',QuotientGroup.ker_mk']

/-- Die Voraussetzung `Tail` für ein konkretes Gruppengesetz. -/
theorem tail_of_layers (a : Law 2048) (h2 : layer (isoType a) 2 = 1)
    (h3 : layer (isoType a) 3 = 1) (hs : ∃ u ∈ series (Carrier a) 2, u^2 ∉ series (Carrier a) 4) :
    Tail (Carrier a) := by
  have key (i : ℕ) (hi : layer (isoType a) i = 1) :
      (series (Carrier a) (i+1)).relIndex (series (Carrier a) i) = 2 := by
    have h1 := layer_order a i
    rw [hi,pow_one] at h1
    have h2 := Subgroup.relIndex_mul_card (series (Carrier a) (i+1)) (series (Carrier a) i)
    rw [inf_eq_left.mpr (series_antitone (Nat.le_succ i)),← h1,mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
  exact ⟨key 2 h2,key 3 h3,⟨11,series_end (order_law a)⟩,hs⟩

end Gruppen2048.Chain
