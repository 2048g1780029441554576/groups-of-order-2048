module

public import Gruppen2048.Profile
public import Gruppen2048.Extremes

/-!
Die Klassen 1 und 11 der unteren Exponent-2-Reihe bestehen jeweils aus
genau einem Isomorphietyp. Alle übrigen Gruppen benötigen mindestens zwei
Erzeuger in der ersten Schicht.
-/

@[expose] public section

namespace Gruppen2048

/-- Zahl der Isomorphietypen der Ordnung 2048 mit Exponent-2-Klasse c. -/
noncomputable def classCount (c : ℕ) := Nat.card {t : T // height t = c}

theorem height_one_iff (a : Law 2048) :
    height (isoType a) = 1 ↔ ∀ x : Carrier a, x ^ 2 = 1 := by
  rw [← series_one_iff, ← height_mk_le]
  have h := height_pos (isoType a)
  omega

private theorem noncyclic_weight (a : Law 2048) (h : ¬ IsCyclic (Carrier a)) :
    weight (isoType a) 1 ≤ 9 := by
  have hc := noncyclic_first_step (order_law a) (by decide) h
  rw [← series_one_eq, order_series] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- Ein Erzeuger einer zyklischen Gruppe der Ordnung 2048 hat nach zehnmaligem
Quadrieren noch Ordnung zwei. Seine Potenzen liegen in den jeweiligen Gliedern. -/
theorem height_eleven_iff (a : Law 2048) :
    height (isoType a) = 11 ↔ IsCyclic (Carrier a) := by
  constructor
  · intro h
    by_contra hn
    have hu := noncyclic_weight a hn
    have hl := remaining_le (isoType a) 1 10 (by omega)
    omega
  · intro h
    obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := Carrier a)
    have hmem := pow_mem_series x (height (isoType a))
    rw [(height_mk_le a _).mp le_rfl, Subgroup.mem_bot,
      ← orderOf_dvd_iff_pow_eq_one, orderOf_eq_card_of_forall_mem_zpowers hx, order_law] at hmem
    exact le_antisymm (height_le _) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_dvd (Nat.pow_pos (by decide)) hmem))

theorem first_ge_two (t : T) (h : height t < 11) : 2 ≤ layer t 0 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  have hn := mt (height_eleven_iff a).mpr h.ne
  have hw := noncyclic_weight a hn
  change 2 ≤ weight (isoType a) 0 - weight (isoType a) 1
  rw [weight_start]
  omega

private theorem classCount_of_unique {c : ℕ} (a : Law 2048) (ha : height (isoType a) = c)
    (hu : ∀ b : Law 2048, height (isoType b) = c → Nonempty (Carrier b ≃* Carrier a)) :
    classCount c = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨isoType a, ha⟩, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨b, rfl⟩ := Quotient.exists_rep t
  exact Subtype.ext ((isoType_eq_iff b a).mpr (hu b ht))

/-- Die elementarabelsche Gruppe (ℤ/2ℤ)¹¹ vertritt die gesamte Klasse 1. -/
theorem count_one : classCount 1 = 1 := by
  have hc : Nat.card (Multiplicative (Fin 11 → ZMod 2)) = 2048 := by
    change Nat.card (Fin 11 → ZMod 2) = 2048
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
    decide
  obtain ⟨a, ⟨e⟩⟩ := represented _ hc
  have hs : ∀ x : Carrier a, x ^ 2 = 1 := by
    intro x
    apply e.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    change (2 : ℕ) • (e x).toAdd = 0
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  refine classCount_of_unique a ((height_one_iff a).mpr hs) ?_
  intro b hb
  exact elementary_iso ((order_law b).trans (order_law a).symm) ((height_one_iff b).mp hb) hs

/-- Die zyklische Gruppe ℤ/2048ℤ vertritt die gesamte Klasse 11. -/
theorem count_eleven : classCount 11 = 1 := by
  have hc : Nat.card (Multiplicative (ZMod 2048)) = 2048 := by
    change Nat.card (ZMod 2048) = 2048
    rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨a, ⟨e⟩⟩ := represented _ hc
  have ha : IsCyclic (Carrier a) := e.isCyclic.mpr inferInstance
  refine classCount_of_unique a ((height_eleven_iff a).mpr ha) ?_
  intro b hb
  have hb' := (height_eleven_iff b).mp hb
  exact cyclic_iso ((order_law b).trans (order_law a).symm)

end Gruppen2048
