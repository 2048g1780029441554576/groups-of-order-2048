module

public import Gruppen2048.PcSecondLine
public import Gruppen2048.PcLast

/-!
# Zwei unabhängige Werte in der letzten Schicht

Zur Erkennung einer zweidimensionalen letzten Schicht genügen die Quadrate
zweier Vertreter und ihre Kommutatoren mit den Erzeugern. Die Vertreter
dürfen sich von Elementen des vorletzten Gliedes um zentrale Faktoren mit
Quadrat eins unterscheiden.
-/

@[expose] public section

namespace Gruppen2048.PC

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H]

def doubleValues (xs : List G) (u v : G) : List G :=
  u ^ 2 :: v ^ 2 :: (xs.map (fun x => ⁅u,x⁆) ++ xs.map (fun x => ⁅v,x⁆))

def twoFound (l : List G) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y

namespace DoubleLast

variable {k : ℕ} {u v : G} {xs : List G}

private def Central (u : G) : Prop := u ^ 2 = 1 ∧ u ∈ Subgroup.center G

private theorem central_mul (hu : Central u) (hv : Central v) : Central (u*v) := by
  have hc : Commute u v := Subgroup.mem_center_iff.mp hv.2 u
  exact ⟨by rw [hc.mul_pow,hu.1,hv.1,one_mul],(Subgroup.center G).mul_mem hu.2 hv.2⟩

private theorem central_map (q : G →* H) (hq : Function.Surjective q)
    (hu : Central u) : Central (q u) := by
  refine ⟨by rw [← map_pow,hu.1,map_one],Subgroup.mem_center_iff.mpr ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hu.2 x]

private theorem central_gens (q : G →* H) (hq : Function.Surjective q)
    (hx : ∀ x : G, ∃ i, word xs i = x) (h1 : q (u ^ 2) = 1)
    (h2 : ∀ x ∈ xs, q ⁅u,x⁆ = 1) : Central (q u) := by
  refine ⟨by rwa [map_pow] at h1,Subgroup.mem_center_iff.mpr ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq y
  obtain ⟨n,rfl⟩ := hx x
  rw [← word_map q]
  apply word_mul_comm_of_forall
  intro w hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  have hh := h2 z hz
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at hh
  exact hh.symm

/-- Sind alle Testwerte im Kern, endet die Bildreihe schon bei k+1. -/
private theorem ends (q : G →* H) (hq : Function.Surjective q)
    (ht : ∀ x : G, x ∈ series G k → ∃ a : G, (a = 1 ∨ a = u ∨ a = v ∨ a = u*v) ∧
      (a⁻¹*x)^2 = 1 ∧ a⁻¹*x ∈ Subgroup.center G)
    (hx : ∀ x : G, ∃ i, word xs i = x)
    (h : ∀ z ∈ doubleValues xs u v, q z = 1) : series H (k+1) = ⊥ := by
  simp only [doubleValues,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map] at h
  have hu := central_gens q hq hx h.1 h.2.2.1
  have hv := central_gens q hq hx h.2.1 h.2.2.2
  have key (z : H) (hz : z ∈ series H k) : Central z := by
    rw [← series_map q hq] at hz
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hz
    obtain ⟨a,ha,hs,hc⟩ := ht x hx
    have hh : Central (q a) := by
      rcases ha with rfl | rfl | rfl | rfl
      · rw [map_one]
        exact ⟨one_pow _, (Subgroup.center H).one_mem⟩
      · exact hu
      · exact hv
      · rw [map_mul]
        exact central_mul hu hv
    have hd := central_mul hh (central_map q hq (u := a⁻¹*x) ⟨hs,hc⟩)
    rwa [← map_mul,mul_inv_cancel_left] at hd
  exact (series_succ_eq_bot_iff k).mpr
    ⟨fun z hz => (key z hz).1,fun z hz => (key z hz).2⟩

private theorem values_of_image (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2) (hu : π u ∈ series H k) :
    u ^ 2 ∈ series G (k+1) ∧ ∀ x : G, ⁅u,x⁆ ∈ series G (k+1) := by
  rw [← series_map π hπ] at hu
  obtain ⟨a,ha,hπa⟩ := Subgroup.mem_map.mp hu
  let d := a⁻¹*u
  have hd : d ∈ π.ker := by
    rw [MonoidHom.mem_ker,show d = a⁻¹*u from rfl,map_mul,map_inv,hπa,inv_mul_cancel]
  have hc := le_center_of_natCard_eq_two hk hd
  have hs : d ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (hk ▸ π.ker.orderOf_dvd_natCard hd)
  have he : a*d = u := mul_inv_cancel_left a u
  have cm : Commute a d := Subgroup.mem_center_iff.mp hc a
  constructor
  · rw [← he,cm.mul_pow,hs,mul_one]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨a,ha,rfl⟩)
  · intro x
    have hdx : ⁅d,x⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc x).symm
    rw [← he,commutatorElement_mul_left_eq_conj_mul,hdx,mul_one,mul_inv_cancel,one_mul]
    exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top x))

theorem values_mem (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2)
    (hu : π u ∈ series H k) (hv : π v ∈ series H k) (xs : List G) :
    ∀ z ∈ doubleValues xs u v, z ∈ series G (k+1) := by
  obtain ⟨hs,hc⟩ := values_of_image π hπ hk hu
  obtain ⟨ht,hd⟩ := values_of_image π hπ hk hv
  simp only [doubleValues,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map]
  exact ⟨hs,ht,fun x _ => hc x,fun x _ => hd x⟩

/-- Ohne zwei verschiedene nichttriviale Werte ist das letzte Glied
in einer zyklischen Untergruppe der Ordnung höchstens zwei enthalten. -/
private theorem found [Finite G] (hb : series G (k+2) = ⊥)
    (ht : ∀ x : G, x ∈ series G k → ∃ a : G, (a = 1 ∨ a = u ∨ a = v ∨ a = u*v) ∧
      (a⁻¹*x)^2 = 1 ∧ a⁻¹*x ∈ Subgroup.center G)
    (hx : ∀ x : G, ∃ i, word xs i = x)
    (hm : ∀ z ∈ doubleValues xs u v, z ∈ series G (k+1))
    (h4 : Nat.card (series G (k+1)) = 4) : twoFound (doubleValues xs u v) := by
  by_contra hn
  have he : ∃ d ∈ series G (k+1), ∀ z ∈ doubleValues xs u v, z = 1 ∨ z = d := by
    by_cases h : ∃ z ∈ doubleValues xs u v, z ≠ 1
    · obtain ⟨d,hd,hd1⟩ := h
      exact ⟨d,hm d hd,fun z hz => or_iff_not_imp_left.mpr
        (fun hz1 => by_contra fun hne => hn ⟨z,hz,d,hd,hz1,hd1,hne⟩)⟩
    · push Not at h
      exact ⟨1,Subgroup.one_mem _,fun z hz => Or.inl (h z hz)⟩
  obtain ⟨d,hd,h⟩ := he
  obtain ⟨hs,hc⟩ := (series_succ_eq_bot_iff (k+1)).mp hb
  let N := Subgroup.zpowers d
  have : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (hc hd))
  have hl : series G (k+1) ≤ N := by
    apply (series_quotient_eq_bot_iff N _).mp
    apply ends (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) ht hx
    intro z hz
    apply (QuotientGroup.eq_one_iff _).mpr
    rcases h z hz with rfl | rfl
    · exact N.one_mem
    · exact Subgroup.mem_zpowers _
  have hh := Subgroup.card_le_of_le hl
  change Nat.card (series G (k+1)) ≤ Nat.card (Subgroup.zpowers d) at hh
  rw [h4,Nat.card_zpowers] at hh
  have h2 := orderOf_le_of_pow_eq_one (by decide : 0 < 2) (hs d hd)
  omega

private theorem unique_nontrivial {K : Subgroup G} (hc : Nat.card K = 2)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) (h1 : x ≠ 1) (h2 : y ≠ 1) : x = y := by
  obtain ⟨_,_,hu⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hc
  have a := hu ⟨x,hx⟩ (fun h => h1 (congrArg Subtype.val h))
  have b := hu ⟨y,hy⟩ (fun h => h2 (congrArg Subtype.val h))
  exact congrArg Subtype.val (a.trans b.symm)

private theorem ker_le (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2)
    (hh : Nat.card (series H (k+1)) = 2)
    (hm : ∀ z ∈ doubleValues xs u v, z ∈ series G (k+1))
    (ht : twoFound (doubleValues xs u v)) : π.ker ≤ series G (k+1) := by
  obtain ⟨x,hx,y,hy,hx1,hy1,hne⟩ := ht
  have hx' := hm x hx
  have hy' := hm y hy
  have hmap (z : G) (hz : z ∈ series G (k+1)) : π z ∈ series H (k+1) := by
    rw [← series_map π hπ]
    exact Subgroup.mem_map_of_mem π hz
  have he : ∃ z ∈ π.ker, z ∈ series G (k+1) ∧ z ≠ 1 := by
    by_cases ha : π x = 1
    · exact ⟨x,ha,hx',hx1⟩
    by_cases hb : π y = 1
    · exact ⟨y,hb,hy',hy1⟩
    have heq := unique_nontrivial hh (hmap x hx') (hmap y hy') ha hb
    exact ⟨x/y,by rw [MonoidHom.mem_ker,map_div,heq,div_eq_one],
      (series G (k+1)).div_mem hx' hy',div_ne_one.mpr hne⟩
  obtain ⟨z,hz,hz',hz1⟩ := he
  intro w hw
  by_cases hw1 : w = 1
  · rw [hw1]
    exact Subgroup.one_mem _
  rw [unique_nontrivial hk hw hz hw1 hz1]
  exact hz'

end DoubleLast

theorem HasShape.double_iff [Finite G] [Finite H] {p : List ℕ} {k : ℕ}
    (hh : HasShape H (p ++ [1])) (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2) (hl : p.length = k + 1) (hb : series G (k+2) = ⊥)
    (u v : G) (hu : π u ∈ series H k) (hv : π v ∈ series H k)
    (ht : ∀ x : G, x ∈ series G k → ∃ a : G, (a = 1 ∨ a = u ∨ a = v ∨ a = u*v) ∧
      (a⁻¹*x)^2 = 1 ∧ a⁻¹*x ∈ Subgroup.center G)
    (xs : List G) (hx : ∀ x : G, ∃ i, word xs i = x) :
    HasShape G (p ++ [2]) ↔ twoFound (doubleValues xs u v) := by
  have hm := DoubleLast.values_mem π hπ hk hu hv xs
  constructor
  · intro hg
    have h4 := hg.last_two.1
    rw [hl] at h4
    exact DoubleLast.found hb ht hx hm h4
  · intro h
    have hh2 := hh.last.1
    rw [hl] at hh2
    rw [hh.two_iff π hπ hk,hl]
    exact ⟨hb,DoubleLast.ker_le π hπ hk hh2 hm h⟩

end Gruppen2048.PC
