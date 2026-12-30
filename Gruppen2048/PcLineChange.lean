module

public import Gruppen2048.PcLayerFactorBound

/-!
# Wechsel der markierten Erzeuger bei eindimensionalen Faktoren

Zwei Erzeugerlisten `xs` und `ys` derselben Elterngruppe, die denselben Code
präsentieren, führen zu zwei Beschriftungen der eindimensionalen Faktoren
durch Masken. Wir zeigen, dass jede zulässige Maske über `xs` genau einer
zulässigen Maske über `ys` entspricht und dass diese Zuordnung umkehrbar ist.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Jeder Faktor mit Maske `a` über den Erzeugern `xs` ist auch ein Faktor
mit Maske `b` über den Erzeugern `ys`. -/
def LineChange {H : Type} [Group H] (rs : Code) (xs ys : List H) (a b : ℕ) : Prop :=
  ∀ {G : Type} [Group G] {φ : G →* H}, HasLine φ rs xs a → HasLine φ rs ys b

/-- Der Wechsel zu denselben Erzeugern erhält jede Maske. -/
theorem LineChange.refl {H : Type} [Group H] (rs : Code) (xs : List H) (a : ℕ) :
    LineChange rs xs xs a a := by
  intro G _ φ hl
  exact hl

/-- Wechsel der Erzeuger lassen sich hintereinander ausführen. -/
theorem LineChange.trans {H : Type} [Group H] {rs : Code} {xs ys zs : List H}
    {a b c : ℕ} (h : LineChange rs xs ys a b) (h' : LineChange rs ys zs b c) :
    LineChange rs xs zs a c := by
  intro G _ φ hl
  exact h' (h hl)

/-- Jede zulässige Maske wird durch eine Gruppe mit der verlängerten Reihe
und einer Projektion mit Kern der Ordnung zwei realisiert. -/
theorem line_model {H : Type} [Group H] {rs : Code} {xs : List H} {a : ℕ}
    {p : List ℕ} {t : Code → ℕ → Bool}
    (hp : Presents rs xs) (hr : Ready p t rs) (ha : a ∈ viable rs t) :
    ∃ (A : Type) (_ : Group A) (ws : List A) (z : A) (π : A →* H),
      Presents (liftCode rs a) (ws ++ [z]) ∧ HasShape A (p ++ [1]) ∧
        Function.Surjective π ∧ Nat.card π.ker = 2 ∧ ws.map π = xs ∧ π z = 1 := by
  obtain ⟨hn,ht⟩ := List.mem_filter.mp ha
  obtain ⟨A,iA,vs,hv⟩ := normal_sound hr.1 hn
  obtain ⟨ws,z,hw⟩ := split_lift (G := A) (rs := rs) (b := a) ⟨vs,hv⟩
  obtain ⟨π,hπ,hm,hz,_,hker⟩ := hp.project hw hr.1 (liftCode_ok rs a)
  exact ⟨A,iA,ws,z,π,hw,(hr.2 hw).1.mpr ht,hπ,Extension.kernel_card π z hker hz,hm,
    (hker z).mpr (Or.inr rfl)⟩

/-- Trägt eine Gruppe über derselben Projektion Präsentationen zu beiden
Masken, so geht jeder Faktor der ersten Art in einen der zweiten über. -/
theorem line_change_of_model {A H : Type} [iA : Group A] [Group H] {rs : Code}
    {xs ys : List H} {a b : ℕ} (π : A →* H) {ws vs : List A} {z u : A}
    (hw : Presents (liftCode rs a) (ws ++ [z])) (hwm : ws.map π = xs) (hz : π z = 1)
    (hv : Presents (liftCode rs b) (vs ++ [u])) (hvm : vs.map π = ys) (hu : π u = 1) :
    LineChange rs xs ys a b := by
  intro G _ φ hl
  -- Der Faktor wird in das Modell gehoben und dort neu markiert.
  obtain ⟨f,hf⟩ := hl.lift π hw hwm hz
  exact ⟨A,iA,f,π,vs,u,hf,hv,hvm,hu⟩

/-- Zu jeder zulässigen Maske über `xs` gibt es eine zulässige Maske über
`ys`, welche dieselben Faktoren beschreibt. -/
theorem line_change_exists {H : Type} [Group H] {rs : Code} {xs ys : List H} {a : ℕ}
    {p : List ℕ} {t : Code → ℕ → Bool}
    (hp : Presents rs xs) (hq : Presents rs ys) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) :
    ∃ b ∈ viable rs t, LineChange rs xs ys a b ∧ LineChange rs ys xs b a := by
  obtain ⟨A,iA,ws,z,π,hw,hA,hπ,hk,hm,hz⟩ := line_model hp hr ha
  -- Dieselbe Projektion wird bezüglich der Erzeuger `ys` normiert.
  obtain ⟨b,hb,ht,vs,u,hv,hvm,hu⟩ := hq.normal_projection_test hr hA π hπ hk
  exact ⟨b,List.mem_filter.mpr ⟨hb,ht⟩,
    line_change_of_model π hw hm hz hv hvm hu,
    line_change_of_model π hv hvm hu hw hm hz⟩

/-- Die Maske über den neuen Erzeugern ist eindeutig bestimmt. -/
theorem line_change_unique {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {a b c : ℕ} {p : List ℕ} {t : Code → ℕ → Bool}
    (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) (hc : c ∈ viable rs t)
    (h : LineChange rs xs ys a b) (h' : LineChange rs xs ys a c) : b = c := by
  obtain ⟨A,iA,ws,z,π,hw,hA,hπ,hk,hm,hz⟩ := line_model hp hr ha
  have : Finite A := hw.finite
  -- Das Modell selbst besitzt den Faktor mit Maske `a`.
  have hl : HasLine π rs xs a :=
    ⟨A,iA,MonoidHom.id A,π,ws,z,fun _ => rfl,hw,hm,hz⟩
  have hbl : HasLine π rs ys b := h hl
  have hcl : HasLine π rs ys c := h' hl
  obtain ⟨hbn,hbt⟩ := List.mem_filter.mp hb
  obtain ⟨hcn,hct⟩ := List.mem_filter.mp hc
  have hk' : Nat.card π.ker = 2 ^ 1 := by
    rw [pow_one]
    exact hk
  have hv : ∀ d ∈ [c], d ∈ normalBits rs ∧ t rs d = true ∧ HasLine π rs ys d := by
    intro d hd
    rw [List.mem_singleton.mp hd]
    exact ⟨hcn,hct,hcl⟩
  have hf : [c].length + 1 = 2 ^ 1 := by simp
  -- Bei Schichtbreite eins schöpft bereits `c` alle Faktoren aus.
  have hmem : b ∈ [c] :=
    layer_line_exhaust (k := 1) hA hh hpos hπ hk' hq hr
      (List.nodup_singleton c) hv hf b hbn hbt hbl
  exact List.mem_singleton.mp hmem

/-- Ein Wechsel zwischen zulässigen Masken ist umkehrbar. -/
theorem LineChange.reverse {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {a b : ℕ} {p : List ℕ} {t : Code → ℕ → Bool}
    (h : LineChange rs xs ys a b)
    (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) :
    LineChange rs ys xs b a := by
  obtain ⟨c,hc,h1,h2⟩ := line_change_exists hp hq hr ha
  have hbc : b = c := line_change_unique hp hq hh hpos hr ha hb hc h h1
  rw [hbc]
  intro G _ φ hl
  exact h2 hl

/-- Zu jeder zulässigen Maske gehört genau eine zulässige Maske über den
neuen Erzeugern. -/
theorem line_change_existsUnique {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {a : ℕ} {p : List ℕ} {t : Code → ℕ → Bool}
    (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (ha : a ∈ viable rs t) :
    ∃! b, b ∈ viable rs t ∧ LineChange rs xs ys a b := by
  obtain ⟨b,hb,h,_⟩ := line_change_exists hp hq hr ha
  refine ⟨b,⟨hb,h⟩,?_⟩
  rintro c ⟨hc,h'⟩
  exact line_change_unique hp hq hh hpos hr ha hc hb h' h

/-- Verschiedene zulässige Masken haben verschiedene Bilder. -/
theorem line_change_injective {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {a c b : ℕ} {p : List ℕ} {t : Code → ℕ → Bool}
    (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hc : c ∈ viable rs t) (hb : b ∈ viable rs t)
    (h : LineChange rs xs ys a b) (h' : LineChange rs xs ys c b) : a = c :=
  line_change_unique hq hp hh hpos hr hb ha hc
    (LineChange.reverse h hp hq hh hpos hr ha hb)
    (LineChange.reverse h' hp hq hh hpos hr hc hb)

/-- Zusammengehörige zulässige Masken beschreiben über jeder Projektion
gleichwertige Faktorisierungen. -/
theorem LineChange.line_iff {G H : Type} [Group G] [Group H] {rs : Code}
    {xs ys : List H} {a b : ℕ} {p : List ℕ} {t : Code → ℕ → Bool} {φ : G →* H}
    (h : LineChange rs xs ys a b)
    (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) :
    HasLine φ rs xs a ↔ HasLine φ rs ys b := by
  have h' : LineChange rs ys xs b a := LineChange.reverse h hp hq hh hpos hr ha hb
  constructor
  · intro hl
    exact h hl
  · intro hl
    exact h' hl

end Gruppen2048.PC
