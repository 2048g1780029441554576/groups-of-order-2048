module

public import Gruppen2048.MarkedExtract
public import Gruppen2048.CyclicAction
public import Gruppen2048.Feasible
public import Gruppen2048.CyclicActionMarked

/-! Die Profile mit zyklischer Frattinigruppe und die Daten des zentralen Falls. -/

@[expose] public section

namespace Gruppen2048

open Binary

variable {G : Type} [Group G] [Finite G] {d h : ℕ}

theorem cyclic_marked (hh : 2 ≤ h) (hg : Nat.card G = 2^(d+h))
    (hc : IsCyclic (series G 1)) (ho : Nat.card (series G 1) = 2^h)
    (hz : series G 1 ≤ Subgroup.center G) :
    ∃ (p : Marked d) (t : G) (π : G →* V d), HasMarked p h t π := by
  obtain ⟨x,hx⟩ := CyclicAction.exists_generator hc ho (by omega)
  obtain ⟨b⟩ := elementary_iso ((quotient_card hg ho).trans (vector_card d).symm)
    quotient_sq vector_sq
  let π := b.toMonoidHom.comp (QuotientGroup.mk' (P G))
  have hs : Function.Surjective π :=
    b.surjective.comp (QuotientGroup.mk'_surjective (P G))
  have hk : π.ker = Subgroup.zpowers (x ^ 2) := by
    rw [hx]
    ext u
    change b (QuotientGroup.mk' (P G) u) = 1 ↔ u ∈ P G
    rw [b.map_eq_one_iff]
    exact QuotientGroup.eq_one_iff _
  have hx' : orderOf (x^2) = 2^h := by rw [← Nat.card_zpowers, hx, ho]
  obtain ⟨p,hp⟩ := MarkedExtract.exists_marked (x^2) π hh hs hk hx' (hz (sq_mem x)) ⟨x,rfl⟩
  exact ⟨p,_,π,hp⟩

def cyclicShape (d h : ℕ) := d :: List.replicate h 1

theorem cyclic_profile_iff (a : Law 2048) (hs : d+h = 11) (hh : 1 ≤ h) :
    profile (isoType a) = cyclicShape d h ↔
      IsCyclic (series (Carrier a) 1) ∧ Nat.card (series (Carrier a) 1) = 2^h := by
  have hw : weight (isoType a) 1 ≤ 11 := by
    simpa using weight_antitone (isoType a) (show 0 ≤ 1 by decide)
  constructor
  · intro hp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    rw [cyclicShape, List.replicate_succ] at hp
    obtain ⟨hd,he,_⟩ := first_two_layers hp
    constructor
    · apply cyclic_of_second_one (order_law a)
      rw [← layer_order a 1, he, pow_one]
    · rw [layer, weight_start, Nat.zero_add] at hd
      rw [order_series, show weight (isoType a) 1 = k+1 by omega]
  · rintro ⟨hc,ho⟩
    rw [order_series] at ho
    have hh' := Nat.pow_right_injective (by decide : 2 ≤ 2) ho
    have he : layer (isoType a) 0 = d := by rw [layer, weight_start, hh']; omega
    let m := height (isoType a) - 1
    have hm : height (isoType a) = m+1 := by
      have := height_pos (isoType a)
      unfold m
      omega
    have hp : profile (isoType a) = cyclicShape d m := by
      rw [profile, hm, List.range_succ_eq_map, List.map_cons, he, cyclicShape]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.length_map, List.length_range] at hi
        rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact cyclic_tail a hc _ (Nat.succ_pos _) (hm.symm ▸ Nat.succ_lt_succ hi)
    have hsum := profile_sum (isoType a)
    rw [hp, cyclicShape, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at hsum
    exact (show m = h by omega) ▸ hp

end Gruppen2048
