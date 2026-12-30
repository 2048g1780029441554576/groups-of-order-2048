module

public import Gruppen2048.CyclicActionModel
public import Gruppen2048.CyclicProfile

/-!
# Extraktion und Rekonstruktion im nichtzentralen Fall

Der Zentralisator H erfüllt die Annahmen der zentralen Klassifikation.
Zu einer Markierung von H ziehen wir die quadratische Funktion von H/P₁
auf die Koordinaten der Markierung zurück. Die resultierende Erweiterung
ist zur Ausgangsgruppe isomorph.
-/

@[expose] public section

namespace Gruppen2048.CyclicAction

variable {G : Type} [Group G] [Finite G] {d h : ℕ}

theorem first_H_map (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h) :
    (series (H G) 1).map (H G).subtype = series G 1 := by
  rw [first_H hc ho hh, Subgroup.map_subgroupOf_eq_of_le (first_le_H hc)]

theorem H_profile (hh : 2 ≤ h) (hg : Nat.card G = 2 ^ (d + h + 1))
    (hc : IsCyclic (series G 1)) (ho : Nat.card (series G 1) = 2 ^ h)
    (hn : ¬series G 1 ≤ Subgroup.center G) :
    Nat.card (H G) = 2 ^ (d + h) ∧ IsCyclic (series (H G) 1) ∧
      Nat.card (series (H G) 1) = 2 ^ h ∧ series (H G) 1 ≤ Subgroup.center (H G) := by
  have hh' : 0 < h := by omega
  have he := first_H_map hc ho hh'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hi := (H G).card_mul_index
    rw [index_H hc ho hh' hn, hg, pow_succ] at hi
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hi
  · obtain ⟨x, hx⟩ := exists_generator hc ho hh'
    let u : H G := ⟨x, H_of_generator hx⟩
    have hu : series (H G) 1 = Subgroup.zpowers (u ^ 2) := by
      apply Subgroup.map_injective (H G).subtype_injective
      rw [he, MonoidHom.map_zpowers, map_pow]
      exact hx.symm
    rw [hu]
    exact Subgroup.isCyclic_zpowers _
  · rw [← Subgroup.card_map_of_injective (K := series (H G) 1) (H G).subtype_injective, he, ho]
  · rw [first_H hc ho hh']
    exact first_central

end Gruppen2048.CyclicAction

namespace Gruppen2048.Binary.CyclicModel

open Gruppen2048.CyclicAction
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {d h : ℕ} {y : G}
  {p : Marked d} {t : H G} {π : H G →* Multiplicative (Vec d)}

theorem marked_involution (hh : 2 ≤ h) (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hm : HasMarked p h t π) :
    Involution (t.val ^ (2 ^ (h-1) : ℕ)) := by
  have hh' : 0 < h := by omega
  obtain ⟨z, hz⟩ := exists_involution hc ho hh'
  have ht : t.val ∈ series G 1 := by
    have hgen : Subgroup.zpowers t.val = series G 1 := by
      rw [← first_H_map hc ho hh', hm.series_eq, MonoidHom.map_zpowers]
      rfl
    rw [← hgen]
    exact Subgroup.mem_zpowers _
  have horder : orderOf t.val = 2 ^ h := (Subgroup.orderOf_coe t).trans hm.order
  have hs : (t.val ^ (2 ^ (h-1) : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hh', ← horder, pow_orderOf_eq_one]
  have hne : t.val ^ (2 ^ (h-1) : ℕ) ≠ 1 := by
    intro he
    have hu := orderOf_le_of_pow_eq_one (Nat.two_pow_pos _) he
    rw [horder] at hu
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : h-1 < h)).not_ge hu
  rw [(hz.classify _ ((series G 1).pow_mem ht _) hs).resolve_left hne]
  exact hz

omit [Finite G] in
noncomputable def coordinateQ (hm : HasMarked p h t π) (hy : Inverts y) (x : Vec d) : F :=
  CyclicAction.q hy (bar G (Function.surjInv hm.onto (Multiplicative.ofAdd x)))

theorem coordinateQ_apply (hh : 2 ≤ h) (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hm : HasMarked p h t π)
    (hy : Inverts y) (u : H G) :
    coordinateQ hm hy (π u).toAdd = CyclicAction.q hy (bar G u) := by
  unfold coordinateQ
  congr 1
  apply QuotientGroup.eq.mpr
  rw [← first_H hc ho (by omega), ← hm.ker_eq_series, ← π.eq_iff]
  exact (Function.surjInv_eq hm.onto _).symm

theorem coordinateQ_polar (hh : 2 ≤ h) (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hm : HasMarked p h t π) (hy : Inverts y) :
    p.b = Binary.polar (coordinateQ hm hy) := by
  have hz := marked_involution hh hc ho hm
  funext x w
  obtain ⟨a, ha⟩ := hm.onto (Multiplicative.ofAdd x)
  obtain ⟨b, hb⟩ := hm.onto (Multiplicative.ofAdd w)
  have he : (π (a*b)).toAdd = x + w := by rw [map_mul, ha, hb]; rfl
  change π a = Multiplicative.ofAdd x at ha
  change π b = Multiplicative.ofAdd w at hb
  have hbr := congrArg (H G).subtype (hm.bracket a b)
  rw [map_commutatorElement, map_pow, map_pow, ha, hb] at hbr
  have h : Binary.polar (coordinateQ hm hy) x w = CyclicAction.polar hy (bar G a) (bar G b) := by
    rw [Binary.polar, ← he, coordinateQ_apply hh hc ho, CyclicAction.polar, map_mul]
    have hxa : (π a).toAdd = x := congrArg Multiplicative.toAdd ha
    have hwb : (π b).toAdd = w := congrArg Multiplicative.toAdd hb
    rw [← hxa, ← hwb, coordinateQ_apply hh hc ho, coordinateQ_apply hh hc ho]
  rw [h, polar_bar hy hz]
  change _ = bit ⁅(H G).subtype a, (H G).subtype b⁆
  rw [hbr]
  exact (hz.bit_pow _).symm

theorem coordinateQ_isQuad (hh : 2 ≤ h) (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hm : HasMarked p h t π) (hy : Inverts y) :
    IsQuad (coordinateQ hm hy) := by
  constructor
  · have he := coordinateQ_apply hh hc ho hm hy 1
    rw [map_one π, map_one (bar G), q_one] at he
    exact he
  · rw [← coordinateQ_polar hh hc ho hm hy]
    exact p.add

/-- Daten einer vorgegebenen Gruppe, aus einer Markierung des Zentralisators
und einem Element der zweiten Nebenklasse. -/
noncomputable def ofGroup (hh : 2 ≤ h) (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hm : HasMarked p h t π)
    (hy : y ∉ H G) : Data (H G) d h where
  p := p
  t := t
  π := π
  q := ⟨_, coordinateQ_isQuad hh hc ho hm (inverts hc ho (by omega) hy)⟩
  eps := epsilon y
  marked := hm
  hh := hh
  compatible := coordinateQ_polar hh hc ho hm (inverts hc ho (by omega) hy)

theorem ofGroup_value (hh : 2 ≤ h) (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hm : HasMarked p h t π)
    (hy : y ∉ H G) (a : H G) :
    (ofGroup hh hc ho hm hy).value a = CyclicAction.q (inverts hc ho (by omega) hy) (bar G a) :=
  coordinateQ_apply hh hc ho hm (inverts hc ho (by omega) hy) a

theorem ofGroup_equiv (hh : 2 ≤ h) (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2 ^ h) (hm : HasMarked p h t π) (hy : y ∉ H G) :
    let r := ofGroup hh hc ho hm hy
    ∃! e : r.Carrier ≃* G, (∀ a, e (r.incl a) = a.val) ∧ e r.y = y := by
  let r := ofGroup hh hc ho hm hy
  have hn : ¬series G 1 ≤ Subgroup.center G := by
    intro he
    apply hy
    rw [H_eq_top_iff.mpr he]
    exact Subgroup.mem_top _
  have hcard := (H G).card_mul_index
  rw [index_H hc ho (by omega) hn] at hcard
  have hz : Involution r.z.val := marked_involution hh hc ho hm
  have hi := inverts hc ho (by omega) hy
  apply r.universal (H G).subtype y hcard.symm (H G).subtype_injective
  · rw [Subgroup.range_subtype]
    exact hy
  · rw [map_pow]
    exact square_eq_epsilon hi hz
  · intro a
    rw [map_mul, map_inv, map_pow, ofGroup_value]
    exact conjugation hi hz a

/-- Jede Gruppe im nichtzentralen Fall ist eine der konstruierten
Erweiterungen ihres Zentralisators. -/
theorem exists_data (hh : 2 ≤ h) (hg : Nat.card G = 2 ^ (d + h + 1))
    (hc : IsCyclic (series G 1)) (ho : Nat.card (series G 1) = 2 ^ h)
    (hn : ¬series G 1 ≤ Subgroup.center G) :
    ∃ r : Data (H G) d h, Nonempty (r.Carrier ≃* G) := by
  obtain ⟨hg', hc', ho', hz'⟩ := H_profile hh hg hc ho hn
  obtain ⟨p, t, π, hm⟩ := cyclic_marked hh hg' hc' ho' hz'
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (mt H_eq_top_iff.mp hn))
  obtain ⟨e, _, _⟩ := ofGroup_equiv hh hc ho hm hy
  exact ⟨ofGroup hh hc ho hm hy, ⟨e⟩⟩

end Gruppen2048.Binary.CyclicModel
