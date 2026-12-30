module

public import Gruppen2048.FlatCore
public import Gruppen2048.FlatSection

/-! Die konkrete Wahl von Konjugationen und des zentralen Bits in
einer beliebigen Gruppe von Fall II mit e=2. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] [Finite G] {n d e h : ℕ}

namespace Frame

variable (p : Frame G n)

theorem centre (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Nonempty (Centre p.core) := by
  let T := series G (n-1)
  have hc : Nat.card (Multiplicative F) = Nat.card T := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative F ≃ _),Nat.card_eq_fintype_card,
      ZMod.card]
    exact p.top_card.symm
  have hs (x : Multiplicative F) : x^2 = 1 := by
    obtain ⟨i,rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [sq]
    exact congrArg Multiplicative.ofAdd (twice i)
  obtain ⟨a⟩ := elementary_iso hc hs (fun t => Subtype.ext (p.top_sq t.property))
  have hl : T ≤ p.core :=
    le_trans (series_antitone (by have := p.long; omega : 1 ≤ n-1)) p.core_le
  let ι := Subgroup.inclusion hl
  let m := ι.comp a.toMonoidHom
  refine ⟨⟨fun i => m (Multiplicative.ofAdd i),map_one m,fun i j => map_mul m _ _,
    (Subgroup.inclusion_injective hl).comp (a.injective.comp Multiplicative.ofAdd.injective),?_,?_⟩⟩
  · intro i x
    exact Subtype.ext (p.top_comm (a (Multiplicative.ofAdd i)).property x.val).eq
  · intro u hu
    have ht : u.val ∈ T := (p.central_iff he u.property).mp (fun y hy =>
      congrArg Subtype.val (hu ⟨y,hy⟩).eq)
    let t : T := ⟨u.val,ht⟩
    exact ⟨(a.symm t).toAdd,congrArg ι (a.apply_symm_apply t)⟩

theorem chart (hd : Nat.card G = 2^(d+1) * Nat.card (series G 1)) :
    ∃ c : Chart p.core d, ∀ x, p.toAxes.A (c.s x) = 0 := by
  have hc : Nat.card (G ⧸ p.core) = Nat.card (V d) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := p.core))
    rw [← p.core.card_eq_card_quotient_mul_card_subgroup,vector_card,p.size_core,hd,pow_succ,
      mul_assoc]
  have hs (x : G ⧸ p.core) : x^2 = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    change (QuotientGroup.mk' p.core g)^2 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (p.core_le (Binary.sq_mem g))
  obtain ⟨a⟩ := elementary_iso hc hs vector_sq
  let ρ := a.toMonoidHom.comp (QuotientGroup.mk' p.core)
  have hk : ρ.ker = p.core := by
    ext x
    change a (QuotientGroup.mk' p.core x) = 1 ↔ _
    rw [← map_one a,a.injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  have chooseLift (x : Vec d) : ∃ g, ρ g = Multiplicative.ofAdd x ∧ p.toAxes.A g = 0 ∧
      (x = 0 → g = 1) := by
    by_cases h : x = 0
    · exact ⟨1,by rw [h,map_one]; rfl,by rw [Axes.A,commutatorElement_one_right,bit_identity],
        fun _ => rfl⟩
    obtain ⟨g,hg⟩ := (a.surjective.comp (QuotientGroup.mk'_surjective p.core))
      (Multiplicative.ofAdd x)
    change ρ g = _ at hg
    rcases casesF (p.toAxes.A g) with h'|h'
    · exact ⟨g,hg,h',fun k => (h k).elim⟩
    · have hz : ρ p.z = 1 := MonoidHom.mem_ker.mp (show p.z ∈ ρ.ker by rw [hk]; exact p.z_mem)
      exact ⟨g*p.z,by rw [map_mul,hz,mul_one,hg],
        by rw [p.toAxes.A_mul,h',p.toAxes.A_z,twice],fun k => (h k).elim⟩
  choose s ht using chooseLift
  exact ⟨⟨ρ,hk,s,(ht 0).2.2 rfl,fun x => (ht x).1⟩,fun x => (ht x).2.1⟩

end Frame

theorem Shape.two (s : Shape G (d+1) 2 (h+1)) :
    ∃ (p : Frame G (h+5)) (c : Chart p.core d),
      (∀ x, p.toAxes.A (c.s x) = 0) ∧ Nonempty (Centre p.core) ∧
      Nonempty (c.factor.Model ≃* G) ∧
      Nat.card (Factor.Classes c.action) = 2 ^ Fintype.card (Pair d) := by
  obtain ⟨t⟩ := s.tower
  obtain ⟨p⟩ := t.frame
  have hd : Nat.card G = 2^(d+1) * Nat.card (series G 1) := by
    have hc := s.size 0
    rw [series_zero,Subgroup.card_top] at hc
    rw [hc,s.size]
    simp [layers,pow_add]
  have he : Nat.card (series G 1) = Nat.card (series G 2) * 4 := by
    rw [s.size,s.size]
    simp [layers,pow_add,mul_comm]
  obtain ⟨c,hc⟩ := p.chart hd
  obtain ⟨b⟩ := p.centre he
  exact ⟨p,c,hc,⟨b⟩,⟨c.iso⟩,c.factor.classes_card b⟩

end Gruppen2048.Flat
