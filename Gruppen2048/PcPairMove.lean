module

public import Gruppen2048.PcPairQuotient
public import Gruppen2048.PcLineUniversal
public import Gruppen2048.PcLineChange

/-!
# Paarmodelle aus geprüften Zügen

Ein geprüfter Zug zwischen zwei Masken liefert eine einzige Gruppe, die über
derselben Projektion Präsentationen zu beiden Masken trägt. Umgekehrt reicht
für jede Zeile einer Tabelle ein solches Paarmodell, um die Wirkung der
Substitution auf den markierten eindimensionalen Faktoren zu bestimmen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Ein geprüfter Zug mit normaler Ausgangsmaske liefert ein gemeinsames
Modell für die Ausgangsmaske über `xs` und die Zielmaske über den
substituierten Erzeugern. -/
theorem LineMove.pairModel {H : Type} [Group H] {rs : Code} {xs : List H} {g : Images}
    {m : LineMove} (hm : m.valid rs g = true) (hp : Presents rs xs) (hb : Bounded rs)
    (hn : m.src ∈ normalBits rs) : PairModel rs xs (substW xs g) m.src m.dst := by
  simp only [LineMove.valid, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨hg,hv⟩ := hm
  -- Die normale Ausgangsmaske wird durch eine Gruppe realisiert
  obtain ⟨A,iA,us,hu⟩ := normal_sound hb hn
  obtain ⟨ws,z,hw⟩ := split_lift (G := A) (rs := rs) (b := m.src) ⟨us,hu⟩
  -- Die kanonische Projektion auf die Elterngruppe tötet den letzten Erzeuger
  obtain ⟨π,_,hwm,_,_,hker⟩ := hp.project hw hb (liftCode_ok rs m.src)
  have hz : π z = 1 := (hker z).mpr (Or.inr rfl)
  have hr : Realizes (liftCode rs m.src) := ⟨A,iA,_,hw⟩
  have hs : Bounded (liftCode rs m.src) := by
    exact liftCode_bounded hb _
  obtain ⟨hi,hc⟩ := quickMap_sound hr hs hv
  -- Die neuen Erzeuger präsentieren dieselbe Gruppe mit der Zielmaske
  have hd : Presents (liftCode rs m.dst) (substW (ws ++ [z]) m.img ++ [z]) := by
    rw [← fixLast_eq hw]
    exact presents_substW hw (by simp) hi hc
  have hx : rs.length = xs.length := hp.rels.length.symm
  refine ⟨A,iA,π,ws,substW (ws ++ [z]) m.img,z,hw,hwm,hz,hd,?_⟩
  -- In der Elterngruppe zählt jeder Eintrag nur modulo der Codeordnung
  rw [substW_drop π hz, hwm]
  subst hg
  unfold substW
  rw [List.map_map]
  apply List.map_congr_left
  intro n _
  change word xs n = word xs (n % 2 ^ rs.length)
  rw [hx]
  simp only [word_mod]

/-- Besitzt jede Zeile einer Tabelle ein Paarmodell über einer festen
Präsentation der Elterngruppe, so beschreibt die Tabelle die Wirkung der
Substitution auf allen markierten Faktoren. -/
theorem lineAction_of_pairModels {H : Type} [Group H] {rs : Code} {xs : List H} {g : Images}
    {ps : List (ℕ × ℕ)} (hp : Presents rs xs)
    (h : ∀ q ∈ ps, PairModel rs xs (substW xs g) q.1 q.2) : LineAction rs g ps := by
  refine lineAction_of_universal hp ?_
  intro q hq G _ φ hl
  obtain ⟨A,iA,π,ws,vs,z,hw,hwm,hz,hv,hvm⟩ := h q hq
  -- Beide Beschriftungen liegen auf derselben Gruppe über derselben Projektion
  have hc : LineChange rs xs (substW xs g) q.1 q.2 :=
    line_change_of_model π hw hwm hz hv hvm hz
  exact hc hl

end Gruppen2048.PC.Mark
