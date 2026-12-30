module

public import Gruppen2048.PcSpaceFlatLabels

/-!
# Maskenkarten mit ausgeschlossener Ebene aus einem sortierten Listenvergleich

Die XOR-Kombinationen von `e+2` unabhängigen Spalten werden ohne die Null und
ohne die drei nichttrivialen Kombinationen der ersten beiden Spalten
aufgelistet. Stimmt diese Liste nach dem Sortieren mit einer vorgegebenen Liste
`vs` überein, so ist `vs` eine Karte aller Vektoren außerhalb des Kerns von
`dropTwo`.

Hinweis: `byBits` und `mem_byBits` werden hier nicht erneut definiert. Sie
müssen über `PcSpaceFlatLabels` transitiv sichtbar sein. Andernfalls ist das
Modul, das `holeChart_of_sort` enthält, zusätzlich zu importieren.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Ein sortierter Listenvergleich liefert eine Karte mit ausgeschlossener Ebene. -/
theorem flatChart_of_sort (bits : List ℕ) {e m : ℕ} {bs vs : List ℕ}
    (hl : bs.length = e+2) (hb : ∀ a ∈ bs, a < 2 ^ m) (hr : bitRank bs = e+2)
    (hs : byBits bits ((combos bs).filter
        (fun a => a != 0 && a != bs[0]! && a != bs[1]! && a != (bs[0]! ^^^ bs[1]!))) =
      byBits bits vs) :
    FlatChart e bs vs := by
  have hinj : Function.Injective (encode (d := e+2) bs) := encode_injective hl hb hr
  have h0 : encode bs (0 : Vec (e+2)) = 0 := encode_zero bs hl
  -- Die leere Maske liefert den Wert null.
  have hz : ∀ l : List ℕ, applyBits l 0 = 0 := by
    intro l
    induction l with
    | nil => simp [applyBits]
    | cons c cs ih => exact (applyBits_cons_double c cs 0).trans ih
  -- Die Maske `3` addiert genau die ersten beiden Spalten.
  have h3 : ∀ l : List ℕ, 2 ≤ l.length → applyBits l 3 = l[0]! ^^^ l[1]! := by
    intro l hl2
    rcases l with _ | ⟨a, _ | ⟨b, cs⟩⟩
    · simp at hl2
    · simp at hl2
    · have s0 : applyBits (a :: b :: cs) 3 = a ^^^ applyBits (b :: cs) 1 :=
        applyBits_cons_double_add_one a (b :: cs) 1
      have s1 : applyBits (b :: cs) 1 = b ^^^ applyBits cs 0 :=
        applyBits_cons_double_add_one b cs 0
      have s2 : applyBits (a :: b :: cs) 3 = a ^^^ b := by
        rw [s0, s1, hz cs, Nat.xor_zero]
      first
        | exact s2
        | simpa using s2
  -- Der erste Achsenpunkt wird auf die erste Spalte abgebildet.
  have hfirst : encode bs (Space.Axis.first.point e) = bs[0]! := by
    have h := encode_unit hl (0 : Fin (e+2))
    rw [Space.Axis.point_first]
    first
      | exact h
      | simpa using h
  -- Der zweite Achsenpunkt wird auf die zweite Spalte abgebildet.
  have hsecond : encode bs (Space.Axis.second.point e) = bs[1]! := by
    have h := encode_unit hl (Fin.succ (0 : Fin (e+1)))
    rw [Space.Axis.point_second]
    first
      | exact h
      | simpa using h
  -- Der dritte Achsenpunkt wird auf die Summe beider Spalten abgebildet.
  have hboth : encode bs (Space.Axis.both.point e) = bs[0]! ^^^ bs[1]! := by
    have hp : Space.Axis.both.point e = unpack (e+2) 3 := by
      first
        | exact (Space.Axis.point_both e).trans (unpack_xor (e+2) 1 2).symm
        | rfl
    rw [hp]
    exact (encode_apply hl 3).trans (h3 bs (by omega))
  -- Sortieren ändert die Elemente einer Liste nicht.
  have hmem : ∀ a : ℕ,
      a ∈ (combos bs).filter
        (fun a => a != 0 && a != bs[0]! && a != bs[1]! && a != (bs[0]! ^^^ bs[1]!)) ↔
      a ∈ vs := by
    intro a
    have h : a ∈ byBits bits ((combos bs).filter
          (fun a => a != 0 && a != bs[0]! && a != bs[1]! && a != (bs[0]! ^^^ bs[1]!))) ↔
        a ∈ byBits bits vs := by
      rw [hs]
    rw [mem_byBits, mem_byBits] at h
    exact h
  -- Die boolesche Filterbedingung als Aussage.
  have hbool : ∀ a : ℕ,
      (a != 0 && a != bs[0]! && a != bs[1]! && a != (bs[0]! ^^^ bs[1]!)) = true ↔
        a ≠ 0 ∧ a ≠ bs[0]! ∧ a ≠ bs[1]! ∧ a ≠ (bs[0]! ^^^ bs[1]!) := by
    intro a
    simp only [Bool.and_eq_true, bne_iff_ne, and_assoc]
  refine ⟨hl, hinj, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨hc, hn⟩ := List.mem_filter.mp ((hmem a).mpr ha)
    obtain ⟨hn0, hn1, hn2, hn3⟩ := (hbool a).mp hn
    obtain ⟨x, hx⟩ := (mem_combos_iff_encode hl a).mp hc
    have hne : x ≠ 0 := by
      intro h
      exact hn0 (hx.symm.trans ((congrArg (encode (d := e+2) bs) h).trans h0))
    refine ⟨x, hne, ?_, hx⟩
    -- Ein Vektor der Ebene wäre einer der drei Achsenpunkte.
    intro hk
    obtain ⟨s, hsx⟩ := Space.Axis.plane_cases x hk hne
    have hval : a = encode bs (s.point e) :=
      hx.symm.trans (congrArg (encode (d := e+2) bs) hsx.symm)
    cases s with
    | first => exact hn1 (hval.trans hfirst)
    | second => exact hn2 (hval.trans hsecond)
    | both => exact hn3 (hval.trans hboth)
  · rintro ⟨x, hx0, hx1, hx⟩
    -- Kein Achsenpunkt hat den Wert `a`, denn alle liegen in der Ebene.
    have hout : ∀ s : Space.Axis, a ≠ encode bs (s.point e) := by
      intro s h
      have hxs : x = s.point e := hinj (hx.trans h)
      apply hx1
      rw [hxs]
      exact Space.Axis.point_mem_plane s e
    apply (hmem a).mp
    apply List.mem_filter.mpr
    refine ⟨(mem_combos_iff_encode hl a).mpr ⟨x, hx⟩,
      (hbool a).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro h
      exact hx0 (hinj (hx.trans (h.trans h0.symm)))
    · intro h
      exact hout Space.Axis.first (h.trans hfirst.symm)
    · intro h
      exact hout Space.Axis.second (h.trans hsecond.symm)
    · intro h
      exact hout Space.Axis.both (h.trans hboth.symm)

end Gruppen2048.PC.Plane
