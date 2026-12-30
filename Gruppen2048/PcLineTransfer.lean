module

public import Gruppen2048.PcLineChange
public import Gruppen2048.PcLineActions

/-!
# Übertragung von Codes beim Wechsel der markierten Erzeuger

Beschreiben zwei zulässige Masken `a` und `b` denselben eindimensionalen
Faktor bezüglich zweier Erzeugerlisten derselben Elterngruppe, so
präsentieren die beiden verlängerten Codes dieselbe Isomorphieklasse.
Bei der Zählung der Isomorphieklassen genügt daher ein Vertreter je Bahn.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Entsprechen sich zwei zulässige Masken unter einem Erzeugerwechsel, so
gibt es eine Gruppe, die beide verlängerten Codes zugleich besitzt. -/
theorem LineChange.common_model {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {a b : ℕ} {p : List ℕ} {t : Code → ℕ → Bool}
    (h : LineChange rs xs ys a b) (hp : Presents rs xs) (hq : Presents rs ys)
    (hh : HasShape H p) (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) :
    ∃ (A : Type) (_ : Group A),
      HasCode A (liftCode rs a) ∧ HasCode A (liftCode rs b) := by
  obtain ⟨A,iA,ws,z,π,hw,hA,hπ,hk,hm,hz⟩ := line_model hp hr ha
  -- Dieselbe Projektion wird bezüglich der Erzeuger `ys` normiert.
  obtain ⟨c,hc,ht,vs,u,hv,hvm,hu⟩ := hq.normal_projection_test hr hA π hπ hk
  have hcv : c ∈ viable rs t := List.mem_filter.mpr ⟨hc,ht⟩
  have hac : LineChange rs xs ys a c :=
    line_change_of_model π hw hm hz hv hvm hu
  -- Wegen der Eindeutigkeit ist die gefundene Maske bereits `b`.
  have hbc : b = c := line_change_unique hp hq hh hpos hr ha hb hcv h hac
  rw [← hbc] at hv
  exact ⟨A,iA,⟨_,hw⟩,⟨_,hv⟩⟩

/-- Entsprechen sich zwei zulässige Masken unter einem Erzeugerwechsel, so
besitzt eine Gruppe genau dann den einen verlängerten Code, wenn sie den
anderen besitzt. -/
theorem LineChange.equiv {H : Type} [Group H] {rs : Code} {xs ys : List H} {a b : ℕ}
    {p : List ℕ} {t : Code → ℕ → Bool}
    (h : LineChange rs xs ys a b) (hp : Presents rs xs) (hq : Presents rs ys)
    (hh : HasShape H p) (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) {G : Type} [Group G] :
    HasCode G (liftCode rs a) ↔ HasCode G (liftCode rs b) := by
  obtain ⟨A,iA,hAa,hAb⟩ := h.common_model hp hq hh hpos hr ha hb
  -- Beide Richtungen laufen über einen Isomorphismus mit dem Modell.
  constructor
  · intro hG
    obtain ⟨e⟩ := HasCode.equiv hAa hG
    exact HasCode.iso hAb e
  · intro hG
    obtain ⟨e⟩ := HasCode.equiv hAb hG
    exact HasCode.iso hAa e

namespace Mark

/-- Jedes Paar einer Tabellenzeile liefert für jede Erzeugerliste einen
Wechsel der Masken. -/
theorem LineAction.lineChange {H : Type} [Group H] {rs : Code} {g : Images}
    {ps : List (ℕ × ℕ)} {a b : ℕ} (h : LineAction rs g ps) (hbd : Bounded rs)
    (hab : (a,b) ∈ ps) (xs : List H) :
    LineChange rs xs (substW xs g) a b := by
  intro G _ φ hl
  exact h hbd (a,b) hab hl

/-- Die beiden Masken eines Paares einer Tabellenzeile beschreiben dieselbe
Isomorphieklasse, sofern auch die neuen Erzeuger den Code präsentieren. -/
theorem LineAction.equiv {H : Type} [Group H] {rs : Code} {xs : List H} {g : Images}
    {ps : List (ℕ × ℕ)} {a b : ℕ} {p : List ℕ} {t : Code → ℕ → Bool}
    (h : LineAction rs g ps) (hab : (a,b) ∈ ps)
    (hp : Presents rs xs) (hq : Presents rs (substW xs g))
    (hh : HasShape H p) (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) {G : Type} [Group G] :
    HasCode G (liftCode rs a) ↔ HasCode G (liftCode rs b) := by
  have hc : LineChange rs xs (substW xs g) a b := h.lineChange hr.1 hab xs
  exact hc.equiv hp hq hh hpos hr ha hb

end Mark

end Gruppen2048.PC
