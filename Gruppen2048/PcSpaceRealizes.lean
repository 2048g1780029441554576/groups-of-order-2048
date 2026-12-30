module

public import Gruppen2048.PcSpaceLabels

/-!
# Jede gute Basis beschreibt einen zulässigen Unterraum

Die Vektoren, deren Bild unter `encode bs` eine Teilsumme von `ys` ist,
bilden einen Unterraum. Ist `bs` eine Maskenkarte mit genau einer
ausgeschlossenen Geraden und `ys` eine gute Basis der Länge `k`, so hat
dieser Unterraum den Rang `k` und enthält den ersten Einheitsvektor nicht.
Der Rang folgt durch Vergleich der Anzahl der Elemente mit `2 ^ k`.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Die leere Summe gehört zu jeder Kombinationenliste. -/
theorem comboSpace_zero_mem_combos (ys : List ℕ) : 0 ∈ combos ys := by
  rw [combos_eq_zero_cons_tail ys]
  exact List.mem_cons.mpr (Or.inl rfl)

/-- Der Unterraum aller Vektoren, deren Kodierung eine Teilsumme von `ys` ist. -/
def comboSpace {d : ℕ} (bs ys : List ℕ) (hl : bs.length = d) : Submodule F (Vec d) where
  carrier := {x | encode bs x ∈ combos ys}
  zero_mem' := by
    change encode bs (0 : Vec d) ∈ combos ys
    rw [encode_zero bs hl]
    exact comboSpace_zero_mem_combos ys
  add_mem' := by
    intro x y hx hy
    have hx' : encode bs x ∈ combos ys := hx
    have hy' : encode bs y ∈ combos ys := hy
    change encode bs (x + y) ∈ combos ys
    rw [encode_add hl x y]
    exact combos_xor hx' hy'
  smul_mem' := by
    intro c x hx
    have hx' : encode bs x ∈ combos ys := hx
    -- Ein Skalar des Zweierkörpers ist null oder eins.
    have hs : ∀ a : F, a = 0 ∨ a = 1 := by decide
    change encode bs (c • x) ∈ combos ys
    rcases hs c with h | h
    · have h0 : c • x = (0 : Vec d) := by
        rw [h]
        exact zero_smul F x
      rw [h0, encode_zero bs hl]
      exact comboSpace_zero_mem_combos ys
    · have h1 : c • x = x := by
        rw [h]
        exact one_smul F x
      rw [h1]
      exact hx'

/-- Zugehörigkeit zum Unterraum bedeutet, dass die Kodierung eine Teilsumme ist. -/
theorem mem_comboSpace {d : ℕ} {bs ys : List ℕ} (hl : bs.length = d) (x : Vec d) :
    x ∈ comboSpace bs ys hl ↔ encode bs x ∈ combos ys :=
  Iff.rfl

/-- In einer Maskenkarte ist die Null keine zulässige Maske. -/
theorem HoleChart.zero_notMem {e : ℕ} {bs vs : List ℕ} (hc : HoleChart e bs vs) :
    0 ∉ vs := by
  intro h
  obtain ⟨x, hx, _, he⟩ := (hc.mem 0).mp h
  have h0 : encode bs x = encode bs (0 : Vec (e+1)) :=
    he.trans (encode_zero bs hc.len).symm
  exact hx (hc.inj h0)

/-- Die Teilsummen einer guten Basis sind paarweise verschieden. -/
theorem HoleChart.combos_nodup {e k : ℕ} {bs vs ys : List ℕ}
    (hc : HoleChart e bs vs) (hg : GoodBasis k vs ys) : (combos ys).Nodup :=
  (combos_nodup_iff ys).mpr (fun h => hc.zero_notMem (hg.2 0 h))

/-- Jede Teilsumme einer guten Basis ist das Bild eines Vektors. -/
theorem HoleChart.exists_encode {e k : ℕ} {bs vs ys : List ℕ}
    (hc : HoleChart e bs vs) (hg : GoodBasis k vs ys) {a : ℕ} (ha : a ∈ combos ys) :
    ∃ x : Vec (e+1), encode bs x = a := by
  rw [combos_eq_zero_cons_tail ys] at ha
  rcases List.mem_cons.mp ha with h | h
  · exact ⟨0, (encode_zero bs hc.len).trans h.symm⟩
  · obtain ⟨x, _, _, hx⟩ := (hc.mem a).mp (hg.2 a h)
    exact ⟨x, hx⟩

/-- Der Unterraum einer guten Basis der Länge `k` hat genau `2 ^ k` Elemente. -/
theorem HoleChart.card_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : HoleChart e bs vs) (hg : GoodBasis k vs ys) :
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
theorem HoleChart.finrank_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : HoleChart e bs vs) (hg : GoodBasis k vs ys) :
    Module.finrank F (comboSpace bs ys hc.len) = k := by
  have hF : Nat.card F = 2 := Nat.card_zmod 2
  have hp : Nat.card (comboSpace bs ys hc.len) =
      Nat.card F ^ Module.finrank F (comboSpace bs ys hc.len) :=
    Module.natCard_eq_pow_finrank (K := F)
  rw [hc.card_comboSpace hg, hF] at hp
  have hk : k = Module.finrank F (comboSpace bs ys hc.len) :=
    Nat.pow_right_injective (le_refl 2) hp
  exact hk.symm

/-- Der ausgeschlossene Einheitsvektor liegt nicht im Unterraum. -/
theorem HoleChart.unit_notMem_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : HoleChart e bs vs) (hg : GoodBasis k vs ys) :
    (unit 0 : Vec (e+1)) ∉ comboSpace bs ys hc.len := by
  intro hu
  have h : encode bs (unit 0 : Vec (e+1)) ∈ combos ys := (mem_comboSpace hc.len _).mp hu
  rw [combos_eq_zero_cons_tail ys] at h
  rcases List.mem_cons.mp h with h | h
  · -- Die Maske null gehört nur zum Nullvektor.
    have h0 : encode bs (unit 0 : Vec (e+1)) = encode bs (0 : Vec (e+1)) :=
      h.trans (encode_zero bs hc.len).symm
    have hz : (unit 0 : Vec (e+1)) = 0 := hc.inj h0
    have h1 : (if (0 : Fin (e+1)) = 0 then (1 : F) else 0) = 0 := congrFun hz 0
    rw [if_pos rfl] at h1
    have hne : (1 : F) ≠ 0 := by decide
    exact hne h1
  · -- Eine zulässige Maske gehört nie zum ausgeschlossenen Vektor.
    obtain ⟨x, _, hx, he⟩ := (hc.mem _).mp (hg.2 _ h)
    exact hx (hc.inj he)

/-- Die Teilsummen einer guten Basis sind genau die Masken ihres Unterraums. -/
theorem HoleChart.realizes_comboSpace {e k : ℕ} {bs vs ys : List ℕ}
    (hc : HoleChart e bs vs) (hg : GoodBasis k vs ys) :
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
verwirklicht, der den ersten Einheitsvektor nicht enthält. -/
theorem space_of_basis {e k : ℕ} {bs vs ys : List ℕ}
    (hc : HoleChart e bs vs) (hg : GoodBasis k vs ys) :
    ∃ U : Space.Plane (e+1), ValidSpace k U ∧ RealizesSpace bs ys U :=
  ⟨comboSpace bs ys hc.len,
    ⟨hc.finrank_comboSpace hg, hc.unit_notMem_comboSpace hg⟩,
    hc.realizes_comboSpace hg⟩

end Gruppen2048.PC.Plane
