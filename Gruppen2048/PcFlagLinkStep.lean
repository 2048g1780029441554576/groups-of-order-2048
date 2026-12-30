module

public import Gruppen2048.PcFlagLink

/-!
# Rekursionsschritt für Verbindungen zweier Markierungen

Zuerst werden beide Markierungen mit `Shift` verschoben. Nach `Exhausts` sind
die verschobenen Geradenlisten wieder vollständig. Ein Weg zwischen den
verschobenen Markierungen lässt sich dann entlang der Kette in den Stabilisator
eines Vertreters zurückführen. Der Rückweg läuft in umgekehrter Richtung,
deshalb tauschen die beiden Markierungen ihre Rollen und `rev` wird negiert.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

/-- Zwei Substitutionen nacheinander, ausgedrückt durch die schnelle Verkettung. -/
private theorem substW_substW_rapid {H : Type} [Group H] {rs : Code} {zs : List H}
    (hb : Bounded rs) (hz : Presents rs zs) (a b : Images) :
    substW (substW zs a) b = substW zs (rapidCompose rs a b) := by
  rw [substW_comp hz.rels, ← rapidCompose_eq hz hb]

/-- Eine Verschiebung überführt die genaue Geradenliste `ps` in die genaue
Geradenliste `qs` der substituierten Erzeuger. -/
theorem Shift.transported_exact {G H : Type} [Group G] [Group H] {φ : G →* H}
    {rs : Code} {vs ps qs : List ℕ} {f : Images} {xs : List H}
    (hf : Shift rs vs ps f qs) (hx : Presents rs xs)
    (he : Exhausts rs φ vs ps.length) (hex : Exact rs φ xs vs ps) :
    Exact rs φ (substW xs f) vs qs := by
  obtain ⟨hpres, hnodup, hlen, hsend⟩ := hf
  refine he (hpres hx) qs hnodup hlen ?_
  intro q hq
  obtain ⟨hqv, p, hp, hpv, hpq⟩ := hsend q hq
  exact ⟨hqv, hpq ((hex p hpv).mpr hp)⟩

/-- Rekursionsschritt: Für eine feste Gerade `s` der ersten verschobenen
Markierung genügt es, alle Geraden `t` der zweiten verschobenen Markierung mit
demselben Vertreter zu betrachten. Übrig bleibt jeweils ein Verbindungsproblem
für den Stabilisator dieses Vertreters mit vertauschten Rollen. -/
theorem Link.reduce {rs : Code} {vs ps us qs ts : List ℕ} {f g : Images} {hs ls : Moves}
    {a : Atlas} {sub : ℕ → Moves} {s : ℕ} {rev : Bool}
    (hb : Bounded rs) (hf : Shift rs vs ps f qs) (hg : Shift rs vs ps g ts)
    (hu : us ⊆ vs) (hsu : s ∈ us) (hsq : s ∈ qs)
    (h : Chain rs a us hs sub)
    (hnext : ∀ t ∈ ts, t ∈ us → (a.state t).root = (a.state s).root →
      Link rs vs ps (rapidCompose rs g (a.state t).norm)
        (rapidCompose rs f (a.state s).norm) (sub (a.state s).root) ls (!rev)) :
    Link rs vs ps f g hs ls rev := by
  intro G H _ _ φ xs ys hx hy he hex hey hd
  -- Beide verschobenen Markierungen haben genau bekannte Geraden
  have hfx : Exact rs φ (substW xs f) vs qs := hf.transported_exact hx he hex
  have hgy : Exact rs φ (substW ys g) vs ts := hg.transported_exact hy he hey
  have hpx : Presents rs (substW xs f) := hf.1 hx
  have hline : HasLine φ rs (substW xs f) s := (hfx s (hu hsu)).mpr hsq
  -- Rückführung des Weges in den Stabilisator des Vertreters von `s`
  obtain ⟨_, t, htu, hroot, hl, hpath⟩ := h.reduce hpx hd hsu hline
  have hts : t ∈ ts := (hgy t (hu htu)).mp hl
  rw [substW_substW_rapid hb hy, substW_substW_rapid hb hx] at hpath
  -- Der Rückweg beginnt bei `ys`, also werden `xs` und `ys` vertauscht
  have hlink := hnext t hts htu hroot hy hx he hey hex hpath
  cases rev <;> simpa using hlink

end Gruppen2048.PC.Mark.Flag
