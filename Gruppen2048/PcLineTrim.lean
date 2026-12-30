module

public import Gruppen2048.PcLineLinear

/-!
# Lineare Fortsetzung mit gekürztem letztem Schritt

Ist unter den normalisierten Masken genau eine von null verschiedene Maske
nicht zulässig, so kann sie beim Hinzufügen des letzten Basiselements
entfallen. Die Summen der übrigen Basiselemente sind sämtlich zulässig und
werden durch `pairSums_sound` erfasst. Für den letzten Schritt genügt
`LineChange.add`, angewandt auf die verbleibenden zulässigen Summen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

variable {H : Type} [Group H] {rs : Code} {xs ys : List H} {p : List ℕ}
  {t : Code → ℕ → Bool}

/-- Alle Summen von `qs`, das letzte Basiselement `q` und diejenigen Summen
mit `q`, deren Quellmaske in `vs` liegt. -/
def trimmed (vs : List ℕ) (q : LinePair) (qs : List LinePair) : List LinePair :=
  let ys := pairSums qs
  ys ++ q :: ((ys.map fun v => (q.1 ^^^ v.1,q.2 ^^^ v.2)).filter (fun x => vs.contains x.1))

/-- Die Definition von `trimmed` ohne lokale Abkürzung. -/
theorem trimmed_eq (vs : List ℕ) (q : LinePair) (qs : List LinePair) :
    trimmed vs q qs = pairSums qs ++ q ::
      (((pairSums qs).map fun v => (q.1 ^^^ v.1,q.2 ^^^ v.2)).filter
        (fun x => vs.contains x.1)) := rfl

/-- Sind alle verbliebenen Paare zulässig, so folgen ihre Maskenübergänge
bereits aus den Übergängen der Basis. -/
theorem trimmed_sound {vs : List ℕ} {q : LinePair}
    (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (qs : List LinePair)
    (hbase : ∀ r ∈ q :: qs, LineChange rs xs ys r.1 r.2)
    (hviable : ∀ r ∈ trimmed vs q qs, r.1 ∈ viable rs t ∧ r.2 ∈ viable rs t) :
    ∀ r ∈ trimmed vs q qs, LineChange rs xs ys r.1 r.2 := by
  rw [trimmed_eq] at hviable ⊢
  rw [List.forall_mem_cons] at hbase
  -- Der hintere Teil der Basis liefert nur zulässige Summen.
  have hs := pairSums_sound hp hq hh hpos hr qs hbase.2
    (fun r h => hviable r (List.mem_append_left _ h))
  have ha := hviable q (List.mem_append_right _ List.mem_cons_self)
  intro r h
  have hrv := hviable _ h
  rcases List.mem_append.mp h with h | h
  · intro K _ φ hl
    exact hs _ h hl
  rcases List.mem_cons.mp h with rfl | h
  · intro K _ φ hl
    exact hbase.1 hl
  -- Es bleibt eine zulässige Summe mit dem letzten Basiselement.
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  have hv' := hviable _ (List.mem_append_left _ hv)
  intro K _ φ hl
  exact (LineChange.add hbase.1 (hs _ hv) hp hq hh hpos hr ha.1 hv'.1 ha.2 hv'.2 hrv.1).2 hl

/-- Lineare Fortsetzung der Maskenwirkung, wobei im letzten Schritt nicht
zulässige Quellmasken entfallen. -/
theorem lineAction_trim {g pre : Images} {ms : List LineMove} {q : LinePair}
    {qs ps : List LinePair}
    {vs : List ℕ} (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hv : viable rs t = vs)
    (hg : quickMap rs rs g pre = true)
    (hm : ms.all (LineMove.valid rs g) = true)
    (he : ms.map (fun m => (m.src,m.dst)) = q :: qs)
    (hs : trimmed vs q qs = ps)
    (ht : ps.all (fun q => vs.contains q.1 && vs.contains q.2) = true) :
    LineAction rs g ps := by
  subst vs
  subst ps
  obtain ⟨him,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hr.1 hg
  have hq := presents_substW hp rfl him hcov
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at ht
  -- Die Übergänge der Basis sind durch die angegebenen Züge belegt.
  have hb : ∀ r ∈ q :: qs, LineChange rs xs (substW xs g) r.1 r.2 := by
    intro r hmem G _ φ hl
    exact lineAction_of_moves hm he hr.1 r hmem hl
  apply lineAction_of_universal hp
  intro r hmem G _ φ hl
  exact trimmed_sound hp hq hh hpos hr qs hb ht _ hmem hl

end Gruppen2048.PC.Mark
