module

public import Gruppen2048.CyclicLayer

/-!
# Konjugation auf einem zyklischen ersten Glied

Für P = P₁ zyklisch von Zweierpotenzordnung gibt es ein Quadrat x²,
das P erzeugt. Setze a = [y,x]. Konjugation mit y invertiert a und
fixiert a x². Da mindestens einer dieser beiden Elemente P erzeugt,
wirkt y auf P trivial oder invertierend. Die Rechnung benötigt keine
obere Schranke für die Gruppenordnung.
-/

@[expose] public section

namespace Gruppen2048.CyclicAction

open scoped commutatorElement

variable {G : Type} [Group G] {h : ℕ}

/-- Zentralisator des ersten Gliedes. -/
def H (G : Type) [Group G] : Subgroup G := Subgroup.centralizer (series G 1 : Set G)

/-- Das erste Glied als Untergruppe von H. -/
abbrev A (G : Type) [Group G] : Subgroup (H G) := (series G 1).subgroupOf (H G)

theorem mem_H_iff {x : G} : x ∈ H G ↔ ∀ u ∈ series G 1, Commute x u := by
  rw [H, Subgroup.mem_centralizer_iff]
  exact ⟨fun hx u hu => (hx u hu).symm, fun hx u hu => (hx u hu).eq.symm⟩

theorem mem_H_iff_fix {x : G} :
    x ∈ H G ↔ ∀ u ∈ series G 1, MulAut.conj x u = u := by
  rw [mem_H_iff]
  exact ⟨fun hx u hu => (hx u hu).mul_inv_cancel,
    fun hx u hu => mul_inv_eq_iff_eq_mul.mp (hx u hu)⟩

theorem H_eq_top_iff : H G = ⊤ ↔ series G 1 ≤ Subgroup.center G :=
  Subgroup.centralizer_eq_top_iff_subset

theorem comm_mem (x y : G) : ⁅x, y⁆ ∈ series G 1 :=
  Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top x) (Subgroup.mem_top y))

theorem square_mem (x : G) : x ^ 2 ∈ series G 1 := pow_mem_series x 1

theorem H_of_generator {x : G} (hx : Subgroup.zpowers (x ^ 2) = series G 1) :
    x ∈ H G := by
  rw [mem_H_iff, ← hx]
  intro u hu
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  exact ((Commute.refl x).pow_right 2).zpow_right i

theorem first_le_H (hc : IsCyclic (series G 1)) : series G 1 ≤ H G := by
  let := IsCyclic.commGroup (α := series G 1)
  intro x hx
  exact mem_H_iff.mpr fun u hu =>
    congrArg Subtype.val (mul_comm (⟨x, hx⟩ : series G 1) ⟨u, hu⟩)

theorem first_central : A G ≤ Subgroup.center (H G) := by
  intro u hu
  apply Subgroup.mem_center_iff.mpr
  intro x
  exact Subtype.ext (mem_H_iff.mp x.property u.val hu).eq

variable [Finite G]

theorem pow_of_mem {t u : G} (ht : Subgroup.zpowers t = series G 1)
    (hu : u ∈ series G 1) : ∃ n : ℕ, t ^ n = u := by
  rw [← ht] at hu
  exact (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers.mpr hu)

private theorem odd_generates {t : G} (ht : Subgroup.zpowers t = series G 1)
    (hc : Nat.card (series G 1) = 2 ^ h) {n : ℕ} (hn : Odd n) :
    Subgroup.zpowers (t ^ n) = series G 1 := by
  have hn0 : n ≠ 0 := by rw [Nat.odd_iff] at hn; omega
  rw [← ht, Nat.card_zpowers] at hc
  rw [← ht]
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers t n))
  rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow' _ hn0, hc,
    ((Nat.coprime_two_left.mpr hn).pow_left h).gcd_eq_one, Nat.div_one]

/-- Unter den Quadraten findet sich ein Erzeuger des ersten Gliedes. -/
theorem exists_generator (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h) :
    ∃ x : G, Subgroup.zpowers (x ^ 2) = series G 1 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  let t : G := g.val
  have ht : Subgroup.zpowers t = series G 1 := by
    change Subgroup.zpowers ((series G 1).subtype g) = _
    rw [← MonoidHom.map_zpowers, hg, Subgroup.map_top, Subgroup.range_subtype]
  obtain ⟨x, hx⟩ : ∃ x : G, x ^ 2 ∉ Subgroup.zpowers (t ^ 2) := by
    by_contra! hall
    have he : Subgroup.zpowers (t ^ 2) = series G 1 := by
      refine le_antisymm (Subgroup.zpowers_le.mpr (square_mem t)) ?_
      rw [series_one_eq]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      exact hall x
    have ho : orderOf t = 2 ^ h := by rw [← Nat.card_zpowers, ht, hcard]
    have hn := congrArg (fun S : Subgroup G => Nat.card S) he
    rw [Nat.card_zpowers, orderOf_pow' _ (by decide : 2 ≠ 0), ho,
      Nat.gcd_eq_right (dvd_pow_self _ hh.ne'), hcard] at hn
    exact (Nat.div_lt_self (Nat.two_pow_pos h) (by decide : 1 < 2)).ne hn
  obtain ⟨n, hn⟩ := pow_of_mem ht (square_mem x)
  refine ⟨x, hn ▸ ?_⟩
  apply odd_generates ht hcard
  rw [Nat.odd_iff]
  by_contra hno
  apply hx
  rw [← hn, show n = 2 * (n / 2) by omega, pow_mul]
  exact Subgroup.npow_mem_zpowers _ _

/-- Zwei aufeinanderfolgende Potenzen eines Erzeugers können nicht
beide in der Untergruppe der Quadrate liegen. -/
private theorem adjacent {t a : G} (ht : Subgroup.zpowers t = series G 1)
    (hcard : Nat.card (series G 1) = 2 ^ h) (ha : a ∈ series G 1) :
    Subgroup.zpowers a = series G 1 ∨ Subgroup.zpowers (a * t) = series G 1 := by
  obtain ⟨n, rfl⟩ := pow_of_mem ht ha
  by_cases hn : Odd n
  · exact Or.inl (odd_generates ht hcard hn)
  · rw [← pow_succ]
    exact Or.inr (odd_generates ht hcard (by rw [Nat.odd_iff] at *; omega))

omit [Finite G] in
/-- Ist x² ein Erzeuger, dann invertiert y den Kommutator a = [y,x],
während a x² fest bleibt. -/
theorem adjacent_action {x : G} (hx : Subgroup.zpowers (x ^ 2) = series G 1) (y : G) :
    MulAut.conj y ⁅y, x⁆ = ⁅y, x⁆⁻¹ ∧
    MulAut.conj y (⁅y, x⁆ * x ^ 2) = ⁅y, x⁆ * x ^ 2 := by
  have hc := mem_H_iff.mp (H_of_generator hx)
  have he : MulAut.conj y ⁅y, x⁆ = ⁅y, x⁆⁻¹ := by
    have hg : ⁅y * y, x⁆ = 1 := by
      rw [← sq]
      exact (hc _ (square_mem y)).symm.commutator_eq
    rw [commutatorElement_mul_left_eq_conj_mul] at hg
    exact eq_inv_iff_mul_eq_one.mpr hg
  refine ⟨he, ?_⟩
  rw [map_mul, he, map_pow, conj_eq_commutatorElement_mul,
    (hc _ (comm_mem y x)).symm.mul_pow, sq ⁅y, x⁆, ← mul_assoc, inv_mul_cancel_left]

/-- Jedes Element zentralisiert P₁ oder invertiert alle Elemente von P₁. -/
theorem fixes_or_inverts (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h) (y : G) :
    y ∈ H G ∨ ∀ z ∈ series G 1, MulAut.conj y z = z⁻¹ := by
  obtain ⟨x, hx⟩ := exists_generator hc hcard hh
  obtain ⟨hi, hf⟩ := adjacent_action hx y
  rcases adjacent hx hcard (comm_mem y x) with ha | hb
  · right
    intro z hz
    obtain ⟨n, rfl⟩ := pow_of_mem ha hz
    rw [map_pow, hi, inv_pow]
  · left
    apply mem_H_iff_fix.mpr
    intro z hz
    obtain ⟨n, rfl⟩ := pow_of_mem hb hz
    rw [map_pow, hf]

/-- Auch im Zentralisator erzeugen die Quadrate das gesamte P₁. -/
theorem first_H (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h) :
    series (H G) 1 = A G := by
  obtain ⟨x, hx⟩ := exists_generator hc hcard hh
  apply le_antisymm
  · rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u, rfl⟩
    exact square_mem u.val
  · intro u hu
    obtain ⟨n, hn⟩ := pow_of_mem hx (show u.val ∈ series G 1 from hu)
    let v : H G := ⟨x, H_of_generator hx⟩
    have he : (v ^ 2) ^ n = u := Subtype.ext hn
    rw [← he]
    exact (series (H G) 1).pow_mem (square_mem v) n

/-- Zwei invertierende Elemente haben zentralisierendes Produkt. -/
theorem mul_mem_H (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h)
    {x y : G} (hx : x ∉ H G) (hy : y ∉ H G) : x * y ∈ H G := by
  apply mem_H_iff_fix.mpr
  intro u hu
  rw [map_mul, MulAut.mul_apply, (fixes_or_inverts hc hcard hh y).resolve_left hy u hu,
    map_inv, (fixes_or_inverts hc hcard hh x).resolve_left hx u hu, inv_inv]

theorem index_H (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h)
    (hn : ¬series G 1 ≤ Subgroup.center G) : (H G).index = 2 := by
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (mt H_eq_top_iff.mp hn))
  apply Subgroup.index_eq_two_iff.mpr
  refine ⟨y, fun x => ?_⟩
  by_cases hx : x ∈ H G
  · exact Or.inr ⟨hx, fun hxy => hy (((H G).mul_mem_cancel_left hx).mp hxy)⟩
  · exact Or.inl ⟨mul_mem_H hc hcard hh hx hy, hx⟩

theorem index_H_le (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h) : (H G).index ≤ 2 := by
  by_cases hn : series G 1 ≤ Subgroup.center G
  · rw [H_eq_top_iff.mpr hn, Subgroup.index_top]
    decide
  · exact (index_H hc hcard hh hn).le

/-- Außerhalb des Zentralisators hat y² höchstens Ordnung zwei. -/
theorem square_square (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h)
    {y : G} (hy : y ∉ H G) : (y ^ 2) ^ 2 = 1 := by
  have hi := (fixes_or_inverts hc hcard hh y).resolve_left hy _ (square_mem y)
  have hf : MulAut.conj y (y ^ 2) = y ^ 2 := ((Commute.refl y).pow_right 2).mul_inv_cancel
  rw [sq (y ^ 2)]
  exact eq_inv_iff_mul_eq_one.mp (hf.symm.trans hi)

end Gruppen2048.CyclicAction
