module

public import Gruppen2048.PcShape

/-!
# Profile und zentrale Lifts

Grundlegende Sätze über `HasShape`: Invarianz unter Isomorphismen, das
letzte Glied bei einem Profil der Form `p ++ [1]`, der Elternquotient
und die Charakterisierung der Lifts mit Kern der Ordnung 2.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Hilfssätze über Listen und Untergruppen -/

/-- Bis zur Länge von `p` erhöht das Anhängen einer Eins jede Restsumme um eins. -/
theorem sum_drop_append_one (p : List ℕ) :
    ∀ i : ℕ, i ≤ p.length → ((p ++ [1]).drop i).sum = (p.drop i).sum + 1 := by
  induction p with
  | nil =>
    intro i hi
    have h0 : i = 0 := by simpa using hi
    subst h0
    simp
  | cons a p ih =>
    intro i hi
    cases i with
    | zero => simp [Nat.add_assoc]
    | succ i =>
      have hi' : i ≤ p.length := by
        simp only [List.length_cons] at hi
        omega
      simpa only [List.cons_append, List.drop_succ_cons] using ih i hi'

/-- Ab der Länge der Liste sind alle Restsummen null. -/
theorem sum_drop_of_length_le (p : List ℕ) :
    ∀ i : ℕ, p.length ≤ i → (p.drop i).sum = 0 := by
  induction p with
  | nil =>
    intro i _
    simp
  | cons a p ih =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i =>
      have hi' : p.length ≤ i := by
        simp only [List.length_cons] at hi
        omega
      simpa only [List.drop_succ_cons] using ih i hi'

/-- Eine Untergruppe mit genau einem Element ist trivial. -/
theorem eq_bot_of_natCard_eq_one {G : Type} [Group G] {K : Subgroup G}
    (h : Nat.card K = 1) : K = ⊥ := by
  have hs : Subsingleton K := (Nat.card_eq_one_iff_unique.mp h).1
  refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
  have h1 : (⟨x, hx⟩ : K) = 1 := hs.elim _ _
  have h2 := congrArg Subtype.val h1
  exact h2

/-- Ein Normalteiler der Ordnung 2 ist zentral: Das einzige nichttriviale
Element wird durch jede Konjugation auf sich selbst abgebildet. -/
theorem le_center_of_natCard_eq_two {G : Type} [Group G] {N : Subgroup G}
    [hn : N.Normal] (h : Nat.card N = 2) : N ≤ Subgroup.center G := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases hx1 : x = 1
  · rw [hx1, mul_one, one_mul]
  · obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : N)).mp h
    have hc : g * x * g⁻¹ ∈ N := hn.conj_mem x hx g
    have hc1 : g * x * g⁻¹ ≠ 1 := by
      intro he
      apply hx1
      have h4 : g * x = g * 1 := by
        rw [mul_one]
        exact mul_inv_eq_one.mp he
      exact mul_left_cancel h4
    have h1 : (⟨g * x * g⁻¹, hc⟩ : N) = y :=
      hy ⟨g * x * g⁻¹, hc⟩ (fun he ↦ hc1 (congrArg Subtype.val he))
    have h2 : (⟨x, hx⟩ : N) = y :=
      hy ⟨x, hx⟩ (fun he ↦ hx1 (congrArg Subtype.val he))
    have h3 : g * x * g⁻¹ = x := congrArg Subtype.val (h1.trans h2.symm)
    exact mul_inv_eq_iff_eq_mul.mp h3

/-! ## Grundlegende Eigenschaften von Profilen -/

/-- Das Profil ist invariant unter Isomorphismen. -/
theorem HasShape.iso {G H : Type} [Group G] [Group H] {p : List ℕ}
    (hg : HasShape G p) (e : G ≃* H) : HasShape H p := by
  intro i
  rw [← hg i, ← series_iso e i]
  exact (Nat.card_congr
    ((series G i).equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm

/-- Ab der Länge des Profils ist die Reihe trivial. -/
theorem HasShape.series_eq_bot {G : Type} [Group G] {p : List ℕ}
    (hg : HasShape G p) {i : ℕ} (hi : p.length ≤ i) : series G i = ⊥ := by
  apply eq_bot_of_natCard_eq_one
  rw [hg i, sum_drop_of_length_le p i hi, pow_zero]

/-- Endet das Profil mit einer Eins, so hat das letzte nichttriviale Glied
die Ordnung 2, und das folgende Glied ist trivial. -/
theorem HasShape.last {G : Type} [Group G] [Finite G] {p : List ℕ}
    (hg : HasShape G (p ++ [1])) :
    Nat.card (series G p.length) = 2 ∧ series G (p.length + 1) = ⊥ := by
  constructor
  · have h := hg p.length
    rw [sum_drop_append_one p p.length le_rfl,
      sum_drop_of_length_le p p.length le_rfl, zero_add, pow_one] at h
    exact h
  · apply hg.series_eq_bot
    simp only [List.length_append, List.length_singleton]
    exact le_rfl

/-- Der Elternquotient verliert genau den letzten Eintrag des Profils. -/
theorem HasShape.parent {G : Type} [Group G] [Finite G] {p : List ℕ}
    (hg : HasShape G (p ++ [1])) : HasShape (G ⧸ series G p.length) p := by
  intro i
  rcases Nat.lt_or_ge p.length i with hi | hi
  · have hb : series (G ⧸ series G p.length) i = ⊥ :=
      (series_quotient_eq_bot_iff _ i).mpr (series_antitone hi.le)
    rw [hb, Subgroup.card_bot, sum_drop_of_length_le p i hi.le, pow_zero]
  · exact series_quotient_line_card (series_antitone hi) hg.last.1
      (by rw [hg i, sum_drop_append_one p i hi])

/-! ## Lifts mit Kern der Ordnung 2 -/

/-- Hat der Quotient nach einem Normalteiler der Ordnung 2 das Profil `p`
und ist das Glied mit Index `p.length` in G nichttrivial, so hat G das
Profil `p ++ [1]`. -/
theorem HasShape.lift_of_quotient {G : Type} [Group G] [Finite G] {p : List ℕ}
    {N : Subgroup G} [N.Normal] (hq : HasShape (G ⧸ N) p) (hN : Nat.card N = 2)
    (hne : series G p.length ≠ ⊥) : HasShape G (p ++ [1]) := by
  have hle : series G p.length ≤ N :=
    (series_quotient_eq_bot_iff N p.length).mp (hq.series_eq_bot le_rfl)
  -- Das Glied ist nichttrivial und liegt in N, stimmt also mit N überein.
  have h1 : Nat.card (series G p.length) ≠ 1 :=
    fun h ↦ hne (eq_bot_of_natCard_eq_one h)
  have hp : 0 < Nat.card (series G p.length) := Nat.card_pos
  have hcard : Nat.card N ≤ Nat.card (series G p.length) := by
    rw [hN]
    omega
  have heq : series G p.length = N := Subgroup.eq_of_le_of_card_ge hle hcard
  -- N ist zentral und hat Exponent 2, daher endet die Reihe im nächsten Schritt.
  have hend : series G (p.length + 1) = ⊥ := by
    refine (series_succ_eq_bot_iff p.length).mpr
      ⟨?_, hle.trans (le_center_of_natCard_eq_two hN)⟩
    intro x hx
    have hd : orderOf x ∣ Nat.card N := N.orderOf_dvd_natCard (hle hx)
    rw [hN] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  intro i
  rcases Nat.lt_or_ge p.length i with hi | hi
  · have hb : series G i = ⊥ := series_stays (Nat.succ_le_of_lt hi) hend
    have hlen : (p ++ [1]).length ≤ i := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hb, Subgroup.card_bot, sum_drop_of_length_le (p ++ [1]) i hlen, pow_zero]
  · have hNi : N ≤ series G i := heq.ge.trans (series_antitone hi)
    have h := series_quotient_card_mul hNi
    rw [hq i, hN] at h
    rw [sum_drop_append_one p i hi, pow_succ]
    exact h.symm

/-- Ein Lift von H mit Kern der Ordnung 2 hat genau dann das verlängerte
Profil, wenn das Glied mit Index `p.length` nichttrivial ist. -/
theorem HasShape.lift_iff {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {p : List ℕ} (hh : HasShape H p) (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2) :
    HasShape G (p ++ [1]) ↔ series G p.length ≠ ⊥ := by
  constructor
  · intro hg hb
    have h := hg.last.1
    rw [hb, Subgroup.card_bot] at h
    omega
  · intro hne
    have hq : HasShape (G ⧸ π.ker) p :=
      hh.iso (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm
    exact hq.lift_of_quotient hk hne

/-- Bei einem Lift mit verlängertem Profil ist der Kern genau das letzte
nichttriviale Glied und damit durch G eindeutig bestimmt. -/
theorem HasShape.ker_eq {G H : Type} [Group G] [Group H] [Finite G]
    {p : List ℕ} (hg : HasShape G (p ++ [1])) (hh : HasShape H p)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2) :
    π.ker = series G p.length := by
  have hle : series G p.length ≤ π.ker := by
    have hm := (series_map π hπ p.length).trans (hh.series_eq_bot le_rfl)
    rwa [Subgroup.map_eq_bot_iff] at hm
  exact (Subgroup.eq_of_le_of_card_ge hle (hk.trans hg.last.1.symm).le).symm

/-- Der Elternquotient eines solchen Lifts ist isomorph zur Ausgangsgruppe. -/
theorem HasShape.parent_equiv {G H : Type} [Group G] [Group H] [Finite G]
    {p : List ℕ} (hg : HasShape G (p ++ [1])) (hh : HasShape H p)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2) :
    Nonempty ((G ⧸ series G p.length) ≃* H) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (hg.ker_eq hh π hπ hk).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)⟩

end Gruppen2048.PC
