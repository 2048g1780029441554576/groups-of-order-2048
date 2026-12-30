module

public import Gruppen2048.PcSpaceLabels

/-!
# Maskenkarten aus einem sortierten Listenvergleich

Die XOR-Kombinationen von `e+1` unabhängigen Spalten werden ohne die Null und
ohne die erste Spalte aufgelistet. Stimmt diese Liste nach dem Sortieren mit
einer vorgegebenen Liste `vs` überein, so ist `vs` eine Karte aller
nichttrivialen Vektoren außerhalb der ausgeschlossenen Geraden.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Sortieren nach frei gewählten Bitpositionen. Die Reihenfolge spielt
für den Beweis keine Rolle, da jeder Eintrag in genau einem Zweig bleibt. -/
def byBits : List ℕ → List ℕ → List ℕ
  | [],xs => xs
  | i::is,xs => byBits is (xs.filter (fun x => !(x.testBit i))) ++
      byBits is (xs.filter (fun x => x.testBit i))

theorem mem_byBits (a : ℕ) (is xs : List ℕ) : a ∈ byBits is xs ↔ a ∈ xs := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [byBits,List.mem_append,ih,ih,List.mem_filter,List.mem_filter]
    cases a.testBit i <;> simp

/-- Ein sortierter Listenvergleich liefert eine Karte mit ausgeschlossener Geraden. -/
theorem holeChart_of_sort (bits : List ℕ) {e m : ℕ} {bs vs : List ℕ}
    (hl : bs.length = e+1) (hb : ∀ a ∈ bs, a < 2 ^ m) (hr : bitRank bs = e+1)
    (hs : byBits bits ((combos bs).filter (fun a => a != 0 && a != bs[0]!)) = byBits bits vs) :
    HoleChart e bs vs := by
  have hinj : Function.Injective (encode (d := e+1) bs) := encode_injective hl hb hr
  have h0 : encode bs (0 : Vec (e+1)) = 0 := encode_zero bs hl
  -- Der ausgeschlossene Einheitsvektor wird auf die erste Spalte abgebildet.
  have h1 : encode bs (unit 0 : Vec (e+1)) = bs[0]! := by
    have h := encode_unit hl (0 : Fin (e+1))
    first
      | exact h
      | simpa using h
  -- Sortieren ändert die Elemente einer Liste nicht.
  have hmem : ∀ a : ℕ,
      a ∈ (combos bs).filter (fun a => a != 0 && a != bs[0]!) ↔ a ∈ vs := by
    intro a
    have h : a ∈ byBits bits ((combos bs).filter (fun a => a != 0 && a != bs[0]!)) ↔
        a ∈ byBits bits vs := by
      rw [hs]
    rw [mem_byBits, mem_byBits] at h
    exact h
  -- Die boolesche Filterbedingung als Aussage.
  have hbool : ∀ a : ℕ,
      (a != 0 && a != bs[0]!) = true ↔ a ≠ 0 ∧ a ≠ bs[0]! := by
    intro a
    simp only [Bool.and_eq_true, bne_iff_ne]
  refine ⟨hl, hinj, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨hc, hn⟩ := List.mem_filter.mp ((hmem a).mpr ha)
    obtain ⟨hn0, hn1⟩ := (hbool a).mp hn
    obtain ⟨x, hx⟩ := (mem_combos_iff_encode hl a).mp hc
    refine ⟨x, ?_, ?_, hx⟩
    · intro h
      exact hn0 (hx.symm.trans ((congrArg (encode (d := e+1) bs) h).trans h0))
    · intro h
      exact hn1 (hx.symm.trans ((congrArg (encode (d := e+1) bs) h).trans h1))
  · rintro ⟨x, hx0, hx1, hx⟩
    apply (hmem a).mp
    apply List.mem_filter.mpr
    refine ⟨(mem_combos_iff_encode hl a).mpr ⟨x, hx⟩, (hbool a).mpr ⟨?_, ?_⟩⟩
    -- Beide Ausschlüsse folgen aus der Injektivität der Kodierung.
    · intro h
      exact hx0 (hinj (hx.trans (h.trans h0.symm)))
    · intro h
      exact hx1 (hinj (hx.trans (h.trans h1.symm)))

end Gruppen2048.PC.Plane
