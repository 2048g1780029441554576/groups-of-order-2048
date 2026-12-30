module

public import Gruppen2048.PcFamily

/-!
# Profile mit zweidimensionaler letzter Schicht

Für Profile der Form `p ++ [2]` hat das letzte nichttriviale Reihenglied
die Ordnung 4. Teilt man durch eine Gerade darin, so entsteht das Profil
`p ++ [1]`. Umgekehrt hat ein Lift mit Kern der Ordnung 2 über einer Gruppe
mit Profil `p ++ [1]` genau dann das Profil `p ++ [2]`, wenn die Reihe nicht
länger wird und der Kern im letzten Glied liegt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Restsummen und letztes Glied -/

/-- Bis zur Länge von `p` erhöht das Anhängen von `n` jede Restsumme um `n`. -/
theorem sum_drop_append_singleton (p : List ℕ) (n : ℕ) :
    ∀ i : ℕ, i ≤ p.length → ((p ++ [n]).drop i).sum = (p.drop i).sum + n := by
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

/-- Endet das Profil mit einer Zwei, so hat das letzte nichttriviale Glied
die Ordnung 4, und das folgende Glied ist trivial. -/
theorem HasShape.last_two {G : Type} [Group G] {p : List ℕ}
    (hg : HasShape G (p ++ [2])) :
    Nat.card (series G p.length) = 4 ∧ series G (p.length + 1) = ⊥ := by
  constructor
  · have h := hg p.length
    rw [sum_drop_append_singleton p 2 p.length le_rfl,
      sum_drop_of_length_le p p.length le_rfl, zero_add] at h
    exact h.trans (by simp)
  · apply hg.series_eq_bot
    simp only [List.length_append, List.length_singleton]
    exact le_rfl

/-! ## Quotienten nach einer Geraden der letzten Schicht -/

/-- Jede Gerade im letzten Glied liefert einen Quotienten, dessen letzte
Schicht nur noch die Dimension eins hat. -/
theorem HasShape.quotient_of_two {G : Type} [Group G] [Finite G] {p : List ℕ}
    {N : Subgroup G} [N.Normal] (hg : HasShape G (p ++ [2]))
    (hle : N ≤ series G p.length) (hN : Nat.card N = 2) :
    HasShape (G ⧸ N) (p ++ [1]) := by
  intro i
  rcases Nat.lt_or_ge p.length i with hi | hi
  · have hG : series G i = ⊥ := series_stays (Nat.succ_le_of_lt hi) hg.last_two.2
    have hb : series (G ⧸ N) i = ⊥ := by
      refine (series_quotient_eq_bot_iff N i).mpr ?_
      rw [hG]
      exact bot_le
    have hlen : (p ++ [1]).length ≤ i := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hb, Subgroup.card_bot, sum_drop_of_length_le (p ++ [1]) i hlen, pow_zero]
  · have hNi : N ≤ series G i := hle.trans (series_antitone hi)
    have hc : Nat.card (series G i) = 2 ^ ((p.drop i).sum + 2) := by
      rw [hg i, sum_drop_append_singleton p 2 i hi]
    rw [sum_drop_append_one p i hi]
    exact series_quotient_line_card (k := (p.drop i).sum + 1) hNi hN hc

/-- Umkehrung: Hat der Quotient nach einem Normalteiler der Ordnung 2 das
Profil `p ++ [1]`, liegt dieser im Glied mit Index `p.length` und ist das
folgende Glied trivial, so hat G das Profil `p ++ [2]`. -/
theorem HasShape.two_of_quotient {G : Type} [Group G] [Finite G] {p : List ℕ}
    {N : Subgroup G} [N.Normal] (hq : HasShape (G ⧸ N) (p ++ [1]))
    (hN : Nat.card N = 2) (hle : N ≤ series G p.length)
    (hend : series G (p.length + 1) = ⊥) : HasShape G (p ++ [2]) := by
  intro i
  rcases Nat.lt_or_ge p.length i with hi | hi
  · have hb : series G i = ⊥ := series_stays (Nat.succ_le_of_lt hi) hend
    have hlen : (p ++ [2]).length ≤ i := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hb, Subgroup.card_bot, sum_drop_of_length_le (p ++ [2]) i hlen, pow_zero]
  · have hNi : N ≤ series G i := hle.trans (series_antitone hi)
    have h := series_quotient_card_mul hNi
    rw [hq i, hN, sum_drop_append_one p i hi] at h
    rw [sum_drop_append_singleton p 2 i hi]
    exact h.symm.trans (pow_succ (2 : ℕ) ((p.drop i).sum + 1)).symm

/-- Jede Gruppe mit Profil `p ++ [2]` besitzt einen Normalteiler der
Ordnung 2 im letzten Glied, dessen Quotient das Profil `p ++ [1]` hat. -/
theorem HasShape.two_parent {G : Type} [Group G] [Finite G] {p : List ℕ}
    (hg : HasShape G (p ++ [2])) :
    ∃ (N : Subgroup G) (_ : N.Normal), N ≤ series G p.length ∧ Nat.card N = 2 ∧
      HasShape (G ⧸ N) (p ++ [1]) := by
  obtain ⟨N, hlt, hN, hnorm⟩ := exists_last_line hg.last_two.2 hg.last_two.1.ge
  exact ⟨N, hnorm, hlt.le, hN, hg.quotient_of_two hlt.le hN⟩

/-- Charakterisierung des Profils `p ++ [2]` allein durch einen Quotienten
nach einer Geraden und das Verschwinden des folgenden Gliedes. -/
theorem HasShape.two_iff_exists_quotient {G : Type} [Group G] [Finite G]
    {p : List ℕ} :
    HasShape G (p ++ [2]) ↔ series G (p.length + 1) = ⊥ ∧
      ∃ (N : Subgroup G) (_ : N.Normal), N ≤ series G p.length ∧ Nat.card N = 2 ∧
        HasShape (G ⧸ N) (p ++ [1]) := by
  constructor
  · intro hg
    exact ⟨hg.last_two.2, hg.two_parent⟩
  · rintro ⟨hend, N, hnorm, hle, hN, hq⟩
    exact hq.two_of_quotient hN hle hend

/-! ## Lifts mit Kern der Ordnung 2 -/

/-- Hat G das Profil `p ++ [2]` und das Bild H das Profil `p ++ [1]`, so
liegt ein Kern der Ordnung 2 im letzten Glied von G. Andernfalls wäre die
Projektion auf diesem Glied injektiv, und es gälte 4 = 2. -/
theorem HasShape.ker_le_of_two {G H : Type} [Group G] [Group H] [Finite H]
    {p : List ℕ} (hg : HasShape G (p ++ [2])) (hh : HasShape H (p ++ [1]))
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2) :
    π.ker ≤ series G p.length := by
  by_contra hnot
  obtain ⟨x, hx, hxP⟩ : ∃ x : G, x ∈ π.ker ∧ x ∉ series G p.length := by
    by_contra hall
    apply hnot
    intro x hx
    by_contra hxP
    exact hall ⟨x, hx, hxP⟩
  have hx1 : x ≠ 1 := by
    intro h
    apply hxP
    rw [h]
    exact Subgroup.one_mem _
  -- Der Kern schneidet das letzte Glied trivial.
  have htriv : ∀ a : G, a ∈ π.ker → a ∈ series G p.length → a = 1 := by
    intro a ha haP
    by_contra ha1
    obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : π.ker)).mp hk
    have h1 : (⟨a, ha⟩ : π.ker) = y :=
      hy ⟨a, ha⟩ (fun he ↦ ha1 (congrArg Subtype.val he))
    have h2 : (⟨x, hx⟩ : π.ker) = y :=
      hy ⟨x, hx⟩ (fun he ↦ hx1 (congrArg Subtype.val he))
    have h3 : a = x := congrArg Subtype.val (h1.trans h2.symm)
    apply hxP
    rw [← h3]
    exact haP
  have hm := series_map π hπ p.length
  have hmem : ∀ a : series G p.length, π (a : G) ∈ series H p.length := by
    intro a
    rw [← hm]
    exact Subgroup.mem_map.mpr ⟨(a : G), a.property, rfl⟩
  -- Also ist die Einschränkung der Projektion auf das letzte Glied bijektiv.
  have hbij : Function.Bijective
      (fun a : series G p.length ↦
        (⟨π (a : G), hmem a⟩ : series H p.length)) := by
    constructor
    · intro a b hab
      have hab' : π (a : G) = π (b : G) := by
        have h0 := congrArg Subtype.val hab
        exact h0
      have hker : (a : G) * (b : G)⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hab', mul_inv_cancel]
      have h1 : (a : G) * (b : G)⁻¹ = 1 :=
        htriv _ hker ((series G p.length).mul_mem a.property
          ((series G p.length).inv_mem b.property))
      exact Subtype.ext (mul_inv_eq_one.mp h1)
    · rintro ⟨y, hy⟩
      have hy' : y ∈ (series G p.length).map π := by
        rw [hm]
        exact hy
      obtain ⟨a, ha, hay⟩ := Subgroup.mem_map.mp hy'
      exact ⟨⟨a, ha⟩, Subtype.ext hay⟩
  have hcard : Nat.card (series G p.length) = Nat.card (series H p.length) :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  have h4 := hg.last_two.1
  have h2 := hh.last.1
  omega

/-- Ein Lift mit Kern der Ordnung 2 über einer Gruppe mit Profil `p ++ [1]`
hat genau dann das Profil `p ++ [2]`, wenn das Glied mit Index
`p.length + 1` trivial ist und der Kern im Glied davor liegt. -/
theorem HasShape.two_iff {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {p : List ℕ} (hh : HasShape H (p ++ [1])) (π : G →* H)
    (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2) :
    HasShape G (p ++ [2]) ↔
      series G (p.length + 1) = ⊥ ∧ π.ker ≤ series G p.length := by
  constructor
  · intro hg
    exact ⟨hg.last_two.2, hg.ker_le_of_two hh π hπ hk⟩
  · rintro ⟨hend, hle⟩
    have hq : HasShape (G ⧸ π.ker) (p ++ [1]) :=
      hh.iso (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm
    exact hq.two_of_quotient hk hle hend

end Gruppen2048.PC
