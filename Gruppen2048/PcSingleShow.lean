module

public import Gruppen2048.PcLayerSingle
public import Gruppen2048.PcShowCheck
public import Gruppen2048.PcValid
public import Gruppen2048.PcSeparate

/-!
# Prüfung einzelner Erweiterungen ohne Rechnung

Bei einer eindimensionalen Schicht ist die identische Bilderliste stets ein
gültiger Zeuge für `showCheck`. Schranken, Projektion und Zulässigkeit der
Maske stehen bereits in der Schichtzeile. Die Gültigkeit des Codes und die
Relationen der identischen Bilderliste folgen aus der Existenz einer
Präsentation. Damit entfällt die Auswertung für jede einzelne Erweiterung.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Die identische Bilderliste -/

/-- Alle Einträge der identischen Bilderliste sind Normalwörter. -/
private theorem identBits_lt (n : ℕ) : ∀ i ∈ Mark.ident n, i < 2 ^ n := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hj)

/-- Die identische Bilderliste wächst um genau eine Zweierpotenz. -/
private theorem identBits_succ (n : ℕ) :
    Mark.ident (n + 1) = Mark.ident n ++ [2 ^ n] := by
  simp [Mark.ident, List.range_succ]

/-- Streichen des letzten Bits macht aus der identischen Bilderliste die
Projektion auf die Elterngruppe. -/
private theorem identBits_mod (n : ℕ) :
    List.map (· % 2 ^ n) (Mark.ident (n + 1)) = Mark.ident n ++ [0] := by
  have h1 : List.map (· % 2 ^ n) (Mark.ident n) = Mark.ident n := by
    calc
      _ = List.map id (Mark.ident n) :=
        List.map_congr_left fun i hi => Nat.mod_eq_of_lt (identBits_lt n i hi)
      _ = _ := List.map_id _
  rw [identBits_succ, List.map_append, h1]
  simp only [List.map_cons, List.map_nil, Nat.mod_self]

/-- Für jeden realisierten Code besteht die identische Bilderliste den
beschleunigten Relationstest. -/
theorem checks_fast_identity {ss : Code} (hb : Bounded ss) (hs : Realizes ss) :
    checks (Quick.fast ss) ss (Mark.ident ss.length) = true := by
  obtain ⟨G,_,ws,hp⟩ := hs
  have hlt := identBits_lt ss.length
  rw [checks_fast hp hb ss _ hlt]
  apply hp.rels.to_checks hp.unique hb hlt
  change Relations ss (Mark.substW ws (Mark.ident ss.length))
  rw [Mark.substW_ident hp.rels]
  exact hp.rels

/-! ### Zusammensetzen der Prüfung -/

/-- Die Prüfung `showCheck` folgt aus ihren einzeln bewiesenen Bestandteilen. -/
theorem showCheck_of_parts {rs ss : Code} {bs : List ℕ} {ps : List (ℕ × List ℕ)}
    (hw : within ss = true) (hok : ok ss = true)
    (hlen : ss.length = rs.length + bs.length)
    (hm : isMap ss rs (Mark.ident rs.length ++ List.replicate bs.length 0) = true)
    (hps : ∀ a ∈ (combos bs).tail, a ∈ normalBits rs ∧ ∃ p ∈ ps,
      p.1 = a ∧ (∀ n ∈ p.2, n < 2 ^ (rs.length + 1)) ∧
      p.2.map (· % 2 ^ rs.length) =
        Mark.ident rs.length ++ List.replicate bs.length 0 ∧
      checks (Quick.fast (liftCode rs a)) ss p.2 = true) :
    showCheck rs ss bs ps = true := by
  simp only [showCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hw,hok⟩,hlen⟩,hm⟩,?_⟩
  intro a ha
  obtain ⟨hn,p,hp,h1,hq,hmod,hf⟩ := hps a ha
  exact ⟨hn,p,hp,⟨⟨h1,hq⟩,hmod⟩,hf⟩

/-- Eine eindimensionale Schichtzeile besteht `showCheck` mit der identischen
Bilderliste als einzigem Zeugen. -/
theorem showCheck_single {rs ss : Code} {t : Code → ℕ → Bool} {v : ℕ}
    (hrow : LayerRow t 1 rs [v] ss) (hb : Bounded rs) (he : liftCode rs v = ss) :
    showCheck rs ss [v] [(v, Mark.ident (rs.length+1))] = true := by
  subst ss
  have hc : (combos [v]).tail = [v] := by simp [combos]
  have hn : v ∈ normalBits rs :=
    hrow.normal v (by rw [hc]; exact List.mem_singleton_self v)
  have hreal : Realizes (liftCode rs v) := normal_sound hb hn
  have hcheck := checks_fast_identity hrow.bound hreal
  rw [hrow.size] at hcheck
  refine showCheck_of_parts ((within_iff _).mpr hrow.bound)
    ((ok_iff hrow.bound).mpr hreal) hrow.size hrow.proj ?_
  intro a ha
  rw [hc, List.mem_singleton] at ha
  subst a
  refine ⟨hn, (v, Mark.ident (rs.length + 1)), List.mem_singleton_self _, rfl, ?_, ?_, ?_⟩
  · exact identBits_lt (rs.length + 1)
  · exact identBits_mod rs.length
  · exact hcheck

open Extension in
/-- Für jede zulässige Maske gilt die Prüfung unmittelbar, ohne dass vorher
eine Schichtzeile angegeben werden muss. -/
theorem showCheck_viable {rs : Code} {t : Code → ℕ → Bool} {v : ℕ}
    (hb : Bounded rs) (hv : v ∈ viable rs t) :
    showCheck rs (liftCode rs v) [v] [(v, Mark.ident (rs.length+1))] = true :=
  showCheck_single (layerRow_single hb hv) hb rfl

end Gruppen2048.PC
