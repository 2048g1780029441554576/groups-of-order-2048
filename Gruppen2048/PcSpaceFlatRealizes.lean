module

public import Gruppen2048.PcSpaceFlatLabels

/-!
# Jede gute Basis einer flachen Maskenkarte beschreibt einen zulässigen Unterraum

Ist `bs` eine Maskenkarte, in der alle nichttrivialen Vektoren des Kerns von
`Space.dropTwo e` ausgeschlossen sind, und ist `ys` eine gute Basis der Länge
`k`, so hat der Unterraum `comboSpace bs ys` den Rang `k` und schneidet diesen
Kern nur im Nullvektor. Der Rang folgt durch Vergleich der Anzahl der Elemente
mit `2 ^ k`.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- In einer flachen Maskenkarte ist die Null keine zulässige Maske. -/
theorem FlatChart.zero_notMem {e : ℕ} {bs vs : List ℕ} (hc : FlatChart e bs vs) :
    0 ∉ vs := by
  intro h
  obtain ⟨x, hx, _, he⟩ := (hc.mem 0).mp h
  have h0 : encode bs x = encode bs (0 : Vec (e+2)) :=
    he.trans (encode_zero bs hc.len).symm
  exact hx (hc.inj h0)

/-- Die Teilsummen einer guten Basis sind paarweise verschieden. -/
theorem FlatChart.combos_nodup {e k : ℕ} {bs vs ys : List ℕ}
    (hc : FlatChart e bs vs) (hg : GoodBasis k vs ys) : (combos ys).Nodup :=
  (combos_nodup_iff ys).mpr (fun h => hc.zero_notMem (hg.2 0 h))

/-- Jede Teilsumme einer guten Basis ist das Bild eines Vektors. -/
theorem FlatChart.exists_encode {e k : ℕ} {bs vs ys : List ℕ}
    (hc : FlatChart e bs vs) (hg : GoodBasis k vs ys) {a : ℕ} (ha : a ∈ combos ys) :
    ∃ x : Vec (e+2), encode bs x = a := by
  rw [combos_eq_zero_cons_tail ys] at ha
  rcases List.mem_cons.mp ha with h | h
  · exact ⟨0, (encode_zero bs hc.len).trans h.symm⟩
  · obtain ⟨x, _, _, hx⟩ := (hc.mem a).mp (hg.2 a h)
    exact ⟨x, hx⟩

/-- Der Unterraum einer guten Basis der Länge `k` hat genau `2 ^ k` Elemente. -/
theorem FlatChart.card_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : FlatChart e bs vs) (hg : GoodBasis k vs ys) :
    Nat.card (comboSpace bs ys hc.len) = 2 ^ k := by
  -- Die Kodierung ist eine Bijektion auf die Menge der Teilsummen.
  let f : comboSpace bs ys hc.len → {a : ℕ // a ∈ (combos ys).toFinset} :=
    fun x => ⟨encode bs x.1, List.mem_toFinset.mpr ((mem_comboSpace hc.len x.1).mp x.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have h' : encode bs x.1 = encode bs y.1 := congrArg Subtype.val h
      exact Subtype.ext (hc.inj h')
    · rintro ⟨a, ha⟩
      have ha' : a ∈ combos ys := List.mem_toFinset.mp ha
      obtain ⟨x, hx⟩ := hc.exists_encode hg ha'
      have hxU : x ∈ comboSpace bs ys hc.len := by
        rw [mem_comboSpace, hx]
        exact ha'
      exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
  have h1 : Nat.card (comboSpace bs ys hc.len) =
      Nat.card {a : ℕ // a ∈ (combos ys).toFinset} :=
    Nat.card_congr (Equiv.ofBijective f hf)
  have h2 : Nat.card {a : ℕ // a ∈ (combos ys).toFinset} = (combos ys).toFinset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [h1, h2, List.toFinset_card_of_nodup (hc.combos_nodup hg), combos_length, hg.1]

/-- Der Rang des Unterraums ist die Länge der guten Basis. -/
theorem FlatChart.finrank_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : FlatChart e bs vs) (hg : GoodBasis k vs ys) :
    Module.finrank F (comboSpace bs ys hc.len) = k := by
  have hF : Nat.card F = 2 := Nat.card_zmod 2
  have hp : Nat.card (comboSpace bs ys hc.len) =
      Nat.card F ^ Module.finrank F (comboSpace bs ys hc.len) :=
    Module.natCard_eq_pow_finrank (K := F)
  rw [hc.card_comboSpace hg, hF] at hp
  have hk : k = Module.finrank F (comboSpace bs ys hc.len) :=
    Nat.pow_right_injective (le_refl 2) hp
  exact hk.symm

/-- Der ausgeschlossene Kern schneidet den Unterraum nur im Nullvektor. -/
theorem FlatChart.disjoint_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : FlatChart e bs vs) (hg : GoodBasis k vs ys) :
    Disjoint (Space.dropTwo e).ker (comboSpace bs ys hc.len) := by
  rw [Submodule.disjoint_def]
  intro x hxK hxU
  have h : encode bs x ∈ combos ys := (mem_comboSpace hc.len x).mp hxU
  rw [combos_eq_zero_cons_tail ys] at h
  rcases List.mem_cons.mp h with h | h
  · -- Die Maske null gehört nur zum Nullvektor.
    have h0 : encode bs x = encode bs (0 : Vec (e+2)) :=
      h.trans (encode_zero bs hc.len).symm
    exact hc.inj h0
  · -- Eine zulässige Maske gehört nie zu einem Vektor des Kerns.
    obtain ⟨y, _, hy, he⟩ := (hc.mem _).mp (hg.2 _ h)
    have hyx : y = x := hc.inj he
    rw [hyx] at hy
    exact (hy hxK).elim

/-- Die Teilsummen einer guten Basis sind genau die Masken ihres Unterraums. -/
theorem FlatChart.realizes_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : FlatChart e bs vs) (hg : GoodBasis k vs ys) :
    RealizesSpace bs ys (comboSpace bs ys hc.len) := by
  intro a
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := hc.exists_encode hg ha
    have hxU : x ∈ comboSpace bs ys hc.len := by
      rw [mem_comboSpace, hx]
      exact ha
    exact ⟨x, hxU, hx⟩
  · rintro ⟨x, hxU, hx⟩
    rw [← hx]
    exact (mem_comboSpace hc.len x).mp hxU

/-- Jede gute Basis der Länge `k` wird durch einen Unterraum vom Rang `k`
verwirklicht, der den Kern von `Space.dropTwo e` nur im Nullvektor schneidet. -/
theorem flat_of_basis {e k : ℕ} {bs vs ys : List ℕ}
    (hc : FlatChart e bs vs) (hg : GoodBasis k vs ys) :
    ∃ U : Space.Plane (e+2), FlatValid k U ∧ RealizesSpace bs ys U :=
  ⟨comboSpace bs ys hc.len,
    ⟨hc.finrank_comboSpace hg, hc.disjoint_comboSpace hg⟩,
    hc.realizes_comboSpace hg⟩

end Gruppen2048.PC.Plane
