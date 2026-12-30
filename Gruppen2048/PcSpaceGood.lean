module

public import Gruppen2048.PcSpaceLabels

/-!
# Zulässige Unterräume liefern gute Basen

Eine Liste `ys` der Länge `k` beschreibe die Bilder eines Unterraums `U` vom
Rang `k` unter einer injektiven Kodierung. Dann hat `combos ys` genau `2^k`
Einträge und ebenso viele verschiedene Werte, also keine Wiederholung.
Die nichtleeren Teilsummen sind deshalb genau die Bilder der von null
verschiedenen Vektoren aus `U`. Enthält `U` die ausgeschlossene Gerade nicht,
so ist `ys` eine gute Basis.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Eine Kombination ist die Null oder eine nichtleere Teilsumme. -/
private theorem mem_combos_iff_zero_or_tail (l : List ℕ) (a : ℕ) :
    a ∈ combos l ↔ a = 0 ∨ a ∈ (combos l).tail := by
  have h : a ∈ combos l ↔ a ∈ 0 :: (combos l).tail :=
    iff_of_eq (congrArg (fun m : List ℕ => a ∈ m) (combos_eq_zero_cons_tail l))
  exact h.trans List.mem_cons

/-- Hat eine Liste so viele verschiedene Werte wie Einträge,
so ist sie wiederholungsfrei. -/
private theorem nodup_of_toFinset_card {l : List ℕ}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  have hlen : l.dedup.length = l.length := by
    rw [← List.card_toFinset]
    exact h
  have he : l.dedup = l := (List.dedup_sublist l).eq_of_length hlen
  exact List.dedup_eq_self.mp he

/-- Ein Unterraum vom Rang `k` über dem Zweierkörper hat `2^k` Elemente. -/
private theorem natCard_of_rank {d k : ℕ} {U : Space.Plane d}
    (hk : Space.rankOf U = k) : Nat.card U = 2 ^ k := by
  have hd : Module.finrank F U = k := hk
  have hF : Nat.card F = 2 := Nat.card_zmod 2
  have h : Nat.card U = Nat.card F ^ Module.finrank F U :=
    Module.natCard_eq_pow_finrank (K := F)
  rw [h, hF, hd]

/-- Bei injektiver Kodierung sind die Kombinationen einer Liste passender
Länge paarweise verschieden. -/
private theorem combos_nodup_of_realizes {d k : ℕ} {bs ys : List ℕ} {U : Space.Plane d}
    (hr : RealizesSpace bs ys U) (hi : Function.Injective (encode (d := d) bs))
    (hk : Space.rankOf U = k) (hl : ys.length = k) :
    (combos ys).Nodup := by
  have hU : Nat.card U = 2 ^ k := natCard_of_rank hk
  letI : Fintype U := Fintype.ofFinite U
  have hinj : Function.Injective (fun x : U => encode bs x.1) := by
    intro x y h
    exact Subtype.ext (hi h)
  -- Die Werte der Liste sind das Bild des Unterraums.
  have himg : (combos ys).toFinset =
      Finset.univ.image (fun x : U => encode bs x.1) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, he⟩ := (hr a).mp (List.mem_toFinset.mp ha)
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, he⟩
    · intro ha
      obtain ⟨x, _, he⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr ((hr a).mpr ⟨x.1, x.2, he⟩)
  apply nodup_of_toFinset_card
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hU, combos_length, hl]

/-- Die nichtleeren Teilsummen sind genau die Bilder der von null
verschiedenen Vektoren des Unterraums. -/
theorem RealizesSpace.lines {e k : ℕ} {bs vs ys : List ℕ} {U : Space.Plane (e+1)}
    (hr : RealizesSpace bs ys U) (hc : HoleChart e bs vs) (hu : ValidSpace k U)
    (hl : ys.length = k) (a : ℕ) :
    a ∈ (combos ys).tail ↔ ∃ x : Vec (e+1), x ∈ U ∧ x ≠ 0 ∧ encode bs x = a := by
  have hn : (combos ys).Nodup := combos_nodup_of_realizes hr hc.inj hu.1 hl
  have hz : 0 ∉ (combos ys).tail := (combos_nodup_iff ys).mp hn
  have h0 : encode bs (0 : Vec (e+1)) = 0 := encode_zero bs hc.len
  constructor
  · intro ha
    obtain ⟨x, hx, he⟩ :=
      (hr a).mp ((mem_combos_iff_zero_or_tail ys a).mpr (Or.inr ha))
    refine ⟨x, hx, ?_, he⟩
    intro hx0
    -- Der Nullvektor würde die Null als nichtleere Teilsumme liefern.
    have ha0 : a = 0 := by
      rw [← he, hx0]
      exact h0
    rw [ha0] at ha
    exact hz ha
  · rintro ⟨x, hx, hne, he⟩
    have hm : a ∈ combos ys := (hr a).mpr ⟨x, hx, he⟩
    rcases (mem_combos_iff_zero_or_tail ys a).mp hm with ha0 | ht
    · exact absurd (hc.inj (he.trans (ha0.trans h0.symm))) hne
    · exact ht

/-- Eine Liste passender Länge, die einen zulässigen Unterraum beschreibt,
ist eine gute Basis. -/
theorem RealizesSpace.good {e k : ℕ} {bs vs ys : List ℕ} {U : Space.Plane (e+1)}
    (hr : RealizesSpace bs ys U) (hc : HoleChart e bs vs) (hu : ValidSpace k U)
    (hl : ys.length = k) :
    GoodBasis k vs ys := by
  refine ⟨hl, ?_⟩
  intro a ha
  obtain ⟨x, hx, hne, he⟩ := (RealizesSpace.lines hr hc hu hl a).mp ha
  refine (hc.mem a).mpr ⟨x, hne, ?_, he⟩
  -- Die ausgeschlossene Gerade liegt nicht im Unterraum.
  intro h1
  rw [h1] at hx
  exact hu.2 hx

end Gruppen2048.PC.Plane
