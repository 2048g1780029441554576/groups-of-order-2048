module

public import Gruppen2048.PcLineLinear

/-!
# Schrittweise lineare Fortsetzung der Maskenübergänge

Sind viele der von null verschiedenen Masken nicht zulässig, so lassen sich
nicht alle Summen einer Basis bilden. Statt dessen wird eine Liste von
Schritten der Reihe nach geprüft: Jeder Schritt addiert zwei bereits belegte
Paare, und die Summe muss auf beiden Seiten zulässig sein. Mit
`LineChange.add` überträgt sich der Maskenübergang auf jedes neue Paar.

Die Deklarationen liegen wie in `PcLineLinear` im Namensraum
`Gruppen2048.PC.Mark`.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

variable {H : Type} [Group H] {rs : Code} {xs ys : List H} {p : List ℕ}
  {t : Code → ℕ → Bool}

/-- Komponentenweise Summe zweier Maskenpaare. -/
def addPair (a b : LinePair) : LinePair := (a.1 ^^^ b.1,a.2 ^^^ b.2)

/-- Ein Schritt nennt die beiden Paare, deren Summe hinzugefügt wird. -/
abbrev LineStep := LinePair × LinePair

/-- Prüft die Schritte der Reihe nach. Beide Summanden müssen schon belegt und
beide Komponenten der Summe zulässig sein. Am Ende muss die gesammelte Liste
mit `ps` übereinstimmen; neue Paare stehen dabei jeweils vorn. -/
def checkSteps (vs : List ℕ) : List LinePair → List LineStep → List LinePair → Bool
  | qs, [], ps => qs == ps
  | qs, (a,b)::ss, ps => qs.contains a && qs.contains b &&
    vs.contains (addPair a b).1 && vs.contains (addPair a b).2 &&
    checkSteps vs (addPair a b :: qs) ss ps

/-- Sind alle Ausgangspaare zulässig und als Maskenübergänge belegt, so gilt
dies nach erfolgreicher Prüfung der Schritte auch für die Übergänge aller
Paare der Ergebnisliste. -/
theorem checkSteps_sound (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (ps : List LinePair) (ss : List LineStep) :
    ∀ qs : List LinePair,
      (∀ q ∈ qs, LineChange rs xs ys q.1 q.2) →
      (∀ q ∈ qs, q.1 ∈ viable rs t ∧ q.2 ∈ viable rs t) →
      checkSteps (viable rs t) qs ss ps = true →
      ∀ q ∈ ps, LineChange rs xs ys q.1 q.2 := by
  induction ss with
  | nil =>
    intro qs hbase _ hs
    simp only [checkSteps, beq_iff_eq] at hs
    subst hs
    intro q hmem K _ φ hl
    exact hbase q hmem hl
  | cons s ss ih =>
    intro qs hbase hviable hs
    obtain ⟨a,b⟩ := s
    simp only [checkSteps, Bool.and_eq_true, List.contains_iff_mem] at hs
    obtain ⟨⟨⟨⟨ha,hb⟩,h1⟩,h2⟩,hs⟩ := hs
    have hva := hviable a ha
    have hvb := hviable b hb
    have hsum : a.1 ^^^ b.1 ∈ viable rs t := h1
    -- Der neue Übergang entsteht als Summe zweier schon belegter Übergänge.
    have hadd := LineChange.add (hbase a ha) (hbase b hb) hp hq hh hpos hr
      hva.1 hvb.1 hva.2 hvb.2 hsum
    refine ih (addPair a b :: qs) ?_ ?_ hs
    · intro q hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · intro K _ φ hl
        exact hadd.2 hl
      · intro K _ φ hl
        exact hbase q hmem hl
    · intro q hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨h1,h2⟩
      · exact hviable q hmem

/-- Lineare Fortsetzung der Maskenwirkung entlang einer geprüften Liste von
Schritten. Nur die Basis `qs` wird gesondert auf Zulässigkeit geprüft; für die
übrigen Paare ist dies Teil von `checkSteps`. -/
theorem lineAction_steps {g pre : Images} {ms : List LineMove} {qs ps : List LinePair}
    {ss : List LineStep}
    {vs : List ℕ} (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hv : viable rs t = vs)
    (hg : quickMap rs rs g pre = true)
    (hm : ms.all (LineMove.valid rs g) = true) (he : ms.map (fun m => (m.src,m.dst)) = qs)
    (hs : checkSteps vs qs ss ps = true)
    (ht : qs.all (fun q => vs.contains q.1 && vs.contains q.2) = true) :
    LineAction rs g ps := by
  subst vs
  obtain ⟨him,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hr.1 hg
  have hq := presents_substW hp rfl him hcov
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at ht
  -- Die Übergänge der Basis sind durch die angegebenen Züge belegt.
  have hb : ∀ q ∈ qs, LineChange rs xs (substW xs g) q.1 q.2 := by
    intro q hmem G _ φ hl
    exact lineAction_of_moves hm he hr.1 q hmem hl
  apply lineAction_of_universal hp
  intro q hmem G _ φ hl
  exact checkSteps_sound hp hq hh hpos hr ps ss qs hb ht hs _ hmem hl

end Gruppen2048.PC.Mark
