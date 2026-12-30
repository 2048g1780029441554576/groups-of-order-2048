module

public import Gruppen2048.PcSecondLine
public import Gruppen2048.Extremes

/-!
# Untergruppen vom Index zwei in einer elementaren zentralen Schicht

Es sei `K` eine zentrale Untergruppe von `G`, in der jedes Quadrat trivial
ist. Dann liegt jede echte Untergruppe `L` von `K` in einer Untergruppe `N`
von `K` mit `2 * |N| = |K|`, und `N` ist normal in `G`.

Zum Beweis wählt man `N` maximal unter den echten Untergruppen von `K`, die
`L` enthalten. Nimmt man ein Element `x` aus `K` außerhalb von `N` hinzu, so
entsteht ganz `K`. Also ist `K` die disjunkte Vereinigung von `N` und `N * x`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Hinzunahme einer zentralen Involution -/

/-- Die Vereinigung von `N` und `N * x` für ein zentrales Element `x` mit
trivialem Quadrat. Wegen `x * x = 1` liegt `g` genau dann in `N * x`, wenn
`g * x` in `N` liegt. -/
def adjoinInvolution {G : Type} [Group G] (N : Subgroup G) (x : G)
    (hxx : x * x = 1) (hc : ∀ g : G, g * x = x * g) : Subgroup G where
  carrier := {g : G | g ∈ N ∨ g * x ∈ N}
  one_mem' := Or.inl N.one_mem
  mul_mem' := by
    intro a b ha hb
    change a * b ∈ N ∨ a * b * x ∈ N
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl (N.mul_mem ha hb)
      · refine Or.inr ?_
        rw [mul_assoc]
        exact N.mul_mem ha hb
    · rcases hb with hb | hb
      · have he : a * b * x = a * x * b := by
          rw [mul_assoc, mul_assoc, hc b]
        refine Or.inr ?_
        rw [he]
        exact N.mul_mem ha hb
      · have he : a * x * (b * x) = a * b := by
          calc
            a * x * (b * x) = a * (x * b) * x := by simp only [mul_assoc]
            _ = a * (b * x) * x := by rw [hc b]
            _ = a * b * (x * x) := by simp only [mul_assoc]
            _ = a * b := by rw [hxx, mul_one]
        refine Or.inl ?_
        rw [← he]
        exact N.mul_mem ha hb
  inv_mem' := by
    intro a ha
    change a⁻¹ ∈ N ∨ a⁻¹ * x ∈ N
    rcases ha with ha | ha
    · exact Or.inl (N.inv_mem ha)
    · have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hxx
      have he : (a * x)⁻¹ = a⁻¹ * x := by
        rw [mul_inv_rev, hxi]
        exact (hc a⁻¹).symm
      refine Or.inr ?_
      rw [← he]
      exact N.inv_mem ha

theorem mem_adjoinInvolution {G : Type} [Group G] {N : Subgroup G} {x : G}
    {hxx : x * x = 1} {hc : ∀ g : G, g * x = x * g} {g : G} :
    g ∈ adjoinInvolution N x hxx hc ↔ g ∈ N ∨ g * x ∈ N :=
  Iff.rfl

/-! ## Abzählung der beiden Nebenklassen -/

/-- Wird `K` von `N` und `N * x` überdeckt und liegt `x` in `K`, aber nicht
in `N`, so hat `K` genau doppelt so viele Elemente wie `N`. -/
theorem card_mul_two_of_cover {G : Type} [Group G] [Finite G] {K N : Subgroup G}
    {x : G} (hNK : N ≤ K) (hxK : x ∈ K) (hxN : x ∉ N) (hxx : x * x = 1)
    (hcov : ∀ g ∈ K, g ∈ N ∨ g * x ∈ N) :
    Nat.card N * 2 = Nat.card K := by
  have hback : ∀ g : G, g * x * x = g := by
    intro g
    rw [mul_assoc, hxx, mul_one]
  -- Die beiden Nebenklassen sind disjunkt.
  have hdisj : ∀ a b : G, a ∈ N → b ∈ N → a = b * x → False := by
    intro a b ha hb h
    have h2 : b⁻¹ * a ∈ N := N.mul_mem (N.inv_mem hb) ha
    rw [h, inv_mul_cancel_left] at h2
    exact hxN h2
  let f : N ⊕ N → K :=
    Sum.elim (fun n : N => (⟨(n : G), hNK n.property⟩ : K))
      (fun n : N => (⟨(n : G) * x, K.mul_mem (hNK n.property) hxK⟩ : K))
  have hinj : Function.Injective f := by
    rintro (a | a) (b | b) h
    · have h' : (a : G) = (b : G) := congrArg (fun x : K => (x : G)) h
      exact congrArg Sum.inl (Subtype.ext h')
    · have h' : (a : G) = (b : G) * x := congrArg Subtype.val h
      exact (hdisj a b a.property b.property h').elim
    · have h' : (a : G) * x = (b : G) := congrArg Subtype.val h
      exact (hdisj b a b.property a.property h'.symm).elim
    · have h' : (a : G) * x = (b : G) * x := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext (mul_right_cancel h'))
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    rcases hcov g hg with h | h
    · exact ⟨Sum.inl ⟨g, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨g * x, h⟩, Subtype.ext (hback g)⟩
  have hcard : Nat.card (N ⊕ N) = Nat.card K :=
    Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Nat.card_sum] at hcard
  omega

/-! ## Existenz der Untergruppe vom Index zwei -/

/-- Jede echte Untergruppe `L` eines zentralen elementar abelschen Kerns `K`
liegt in einer Untergruppe vom Index zwei in `K`. Diese ist normal in `G`. -/
theorem exists_layer_line {G : Type} [Group G] [Finite G] {K L : Subgroup G}
    (hz : ∀ x ∈ K, x ^ 2 = 1 ∧ x ∈ Subgroup.center G) (hlt : L < K) :
    ∃ (N : Subgroup G) (_ : N.Normal), L ≤ N ∧ N ≤ K ∧ Nat.card N * 2 = Nat.card K := by
  -- Wähle `N` maximal unter den echten Untergruppen von `K` oberhalb von `L`.
  have hwf : WellFounded (fun A B : Subgroup G => A > B) := wellFounded_gt
  obtain ⟨N, hNS, hmax⟩ :=
    hwf.has_min {N : Subgroup G | L ≤ N ∧ N < K} ⟨L, le_rfl, hlt⟩
  have hLN : L ≤ N := hNS.1
  have hltN : N < K := hNS.2
  have hNK : N ≤ K := hltN.le
  obtain ⟨x, hxK, hxN⟩ := exists_mem_notMem_of_lt hltN
  have hxx : x * x = 1 := by
    rw [← pow_two]
    exact (hz x hxK).1
  have hc : ∀ g : G, g * x = x * g := Subgroup.mem_center_iff.mp (hz x hxK).2
  -- Die Hinzunahme von `x` bleibt in `K`.
  have hMK : adjoinInvolution N x hxx hc ≤ K := by
    intro g hg
    rcases mem_adjoinInvolution.mp hg with h | h
    · exact hNK h
    · have h2 : g * x * x ∈ K := K.mul_mem (hNK h) hxK
      rw [mul_assoc, hxx, mul_one] at h2
      exact h2
  have hNM : N ≤ adjoinInvolution N x hxx hc := by
    intro g hg
    exact mem_adjoinInvolution.mpr (Or.inl hg)
  have hxM : x ∈ adjoinInvolution N x hxx hc := by
    refine mem_adjoinInvolution.mpr (Or.inr ?_)
    rw [hxx]
    exact N.one_mem
  have hlt' : N < adjoinInvolution N x hxx hc := by
    refine lt_of_le_of_ne hNM ?_
    intro he
    apply hxN
    rw [he]
    exact hxM
  -- Aus der Maximalität von `N` folgt, dass ganz `K` entsteht.
  have hMeq : adjoinInvolution N x hxx hc = K := by
    by_contra hne
    exact hmax (adjoinInvolution N x hxx hc)
      ⟨hLN.trans hNM, lt_of_le_of_ne hMK hne⟩ hlt'
  have hcov : ∀ g ∈ K, g ∈ N ∨ g * x ∈ N := by
    intro g hg
    have hgM : g ∈ adjoinInvolution N x hxx hc := hMeq.symm.le hg
    exact mem_adjoinInvolution.mp hgM
  -- Als zentrale Untergruppe ist `N` normal.
  have hnormal : N.Normal := by
    refine ⟨?_⟩
    intro n hn g
    have hgn : g * n = n * g :=
      Subgroup.mem_center_iff.mp (hz n (hNK hn)).2 g
    rw [hgn, mul_assoc, mul_inv_cancel, mul_one]
    exact hn
  exact ⟨N, hnormal, hLN, hNK, card_mul_two_of_cover hNK hxK hxN hxx hcov⟩

end Gruppen2048.PC
