module

public import Gruppen2048.ClassTwo
public import Gruppen2048.Candidates

/-!
Der Quotient nach P₂ hat dieselben ersten beiden Schichten. Dadurch
gilt die Dimensionsschranke für sämtliche Klassen. Ab einem zyklischen
Reihenglied kann jede weitere Schicht nur noch Dimension eins haben.
-/

@[expose] public section

namespace Gruppen2048

open Binary

theorem second_rank_bound (t : T) : layer t 1 ≤ Fintype.card (Pair (layer t 0)) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  let G := Carrier a
  let R := G ⧸ series G 2
  let t := isoType a
  have he : series R 2 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have hk : Nat.card (P R) = 2 ^ layer t 1 := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := series G 2)) ?_
    have h := series_quotient_card_mul (G := G) (N := series G 2)
      (i := 1) (series_antitone (by decide : 1 ≤ 2))
    exact h.trans ((layer_order a 1).symm.trans (Nat.mul_comm _ _))
  have hc : Nat.card R = 2 ^ (layer t 0 + layer t 1) := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := series G 2)) ?_
    rw [← (series G 2).card_eq_card_quotient_mul_card_subgroup, pow_add, Nat.mul_assoc,
      Nat.mul_comm (2 ^ layer t 1)]
    have h0 := layer_order a 0
    rw [series_zero, Subgroup.card_top] at h0
    exact h0.symm.trans ((Nat.mul_comm _ _).trans
      (congrArg (2 ^ layer t 0 * ·) (layer_order a 1).symm))
  obtain ⟨C⟩ := coordinates_exist he hc hk
  obtain ⟨s, _⟩ := quad_complete C.q (C.q_zero he) (C.q_polar he) (C.q_span he)
  have hu := s.property.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hu
  exact hu

theorem cyclic_step_order {G : Type} [Group G] [Finite G] (i : ℕ) [IsCyclic (series G i)] :
    Nat.card (series G i) ≤ Nat.card (series G (i+1)) * 2 := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := series G i)
  have hs : (x.val ^ 2) ∈ series G (i+1) :=
    Subgroup.mem_sup_left (Subgroup.subset_closure ⟨x.val, x.property, rfl⟩)
  let y : series G (i+1) := ⟨x.val ^ 2, hs⟩
  rw [← orderOf_eq_card_of_forall_mem_zpowers hx, Nat.mul_comm]
  apply orderOf_le_of_pow_eq_one (Nat.mul_pos (by decide) Nat.card_pos)
  rw [pow_mul]
  exact Subtype.ext (congrArg (fun z : series G (i+1) => z.val) (pow_card_eq_one' (x := y)))

theorem cyclic_tail (a : Law 2048) (h : IsCyclic (series (Carrier a) 1)) (i : ℕ) (hi : 1 ≤ i)
    (hlt : i < height (isoType a)) : layer (isoType a) i = 1 := by
  have hle : series (Carrier a) i ≤ series (Carrier a) 1 := series_antitone hi
  let : IsCyclic (series (Carrier a) i) :=
    isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have hp := weight_strict (isoType a) i hlt
  have hb := cyclic_step_order (G := Carrier a) i
  rw [← layer_order a i] at hb
  have hpow := Nat.le_of_mul_le_mul_left hb Nat.card_pos
  have hu : layer (isoType a) i ≤ 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  unfold layer at *
  omega

theorem first_two_layers {t : T} {d e : ℕ} {l : List ℕ}
    (h : profile t = d :: e :: l) : layer t 0 = d ∧ layer t 1 = e ∧
    ∀ x ∈ l, ∃ i, 2 ≤ i ∧ i < height t ∧ layer t i = x := by
  have hh : height t = l.length + 2 := by rw [← profile_length, h]; rfl
  unfold profile at h
  rw [hh, List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons,
    List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at h
  refine ⟨h.1, h.2.1, ?_⟩
  intro x hx
  rw [← h.2.2, List.mem_map] at hx
  obtain ⟨i, hi, hix⟩ := hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
  have hu' := List.mem_range.mp hu
  exact ⟨u+2, by omega, by omega, hix⟩

end Gruppen2048
