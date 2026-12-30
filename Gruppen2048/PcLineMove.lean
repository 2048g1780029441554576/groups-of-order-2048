module

public import Gruppen2048.PcLayerCompare
public import Gruppen2048.PcMarkOrbit
public import Gruppen2048.PcMarkQuick

/-!
# Züge zwischen markierten eindimensionalen Faktoren

Ein Zug ersetzt die Erzeuger einer eindimensionalen Erweiterung durch Wörter
in den alten Erzeugern und lässt den zentralen letzten Erzeuger fest. Dabei
geht die Maske `src` in die Maske `dst` über, und die Projektion auf die
Elterngruppe ändert sich um die vorgegebene Substitution `g`. Die Gruppe
und die Abbildungen der Faktorisierung bleiben unverändert.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Zertifikat für den Übergang von der Maske `src` zur Maske `dst`.
Die Liste `img` enthält die Bilder der Elternerzeuger in der Erweiterung,
die Liste `pre` enthält Urbilder aller alten Erzeuger. -/
structure LineMove where
  src : ℕ
  dst : ℕ
  img : Images
  pre : Images

/-- Prüfung eines Zuges über der Substitution `g` der Elternerzeuger. -/
def LineMove.valid (rs : Code) (g : Images) (m : LineMove) : Bool :=
  (m.img.map (· % 2 ^ rs.length) == g) &&
  quickMap (liftCode rs m.dst) (liftCode rs m.src) (fixLast rs m.img) m.pre

/-- Ein geprüfter Zug überführt eine Faktorisierung mit Maske `src` in eine
Faktorisierung mit Maske `dst` über den substituierten Erzeugern. -/
theorem LineMove.apply {rs : Code} {g : Images} {m : LineMove}
    {G H : Type} [Group G] [Group H] {φ : G →* H} {xs : List H}
    (h : m.valid rs g = true) (hb : Bounded rs) (hl : HasLine φ rs xs m.src) :
    HasLine φ rs (substW xs g) m.dst := by
  obtain ⟨A,_,q,ψ,ys,z,hq,hp,hm,hz⟩ := hl
  simp only [LineMove.valid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hg,hv⟩ := h
  -- Die vorhandene Präsentation realisiert den Code der Ausgangsmaske
  have hr : Realizes (liftCode rs m.src) := ⟨A,_,_,hp⟩
  have hs : Bounded (liftCode rs m.src) := by
    exact liftCode_bounded hb _
  obtain ⟨hi,hc⟩ := quickMap_sound hr hs hv
  -- Die neuen Erzeuger präsentieren dieselbe Gruppe mit der Zielmaske
  have hn : Presents (liftCode rs m.dst) (substW (ys ++ [z]) m.img ++ [z]) := by
    rw [← fixLast_eq hp]
    exact presents_substW hp (by simp) hi hc
  have hy : rs.length = ys.length := by simpa using hp.rels.length.symm
  have hx : rs.length = xs.length := by rw [hy, ← hm, List.length_map]
  refine ⟨A,_,q,ψ,substW (ys ++ [z]) m.img,z,hq,hn,?_,hz⟩
  -- In der Elterngruppe zählt jeder Eintrag nur modulo der Codeordnung
  rw [substW_drop ψ hz, hm]
  subst hg
  unfold substW
  rw [List.map_map]
  apply List.map_congr_left
  intro n _
  change word xs n = word xs (n % 2 ^ rs.length)
  rw [hx]
  simp only [word_mod]

end Gruppen2048.PC.Mark
