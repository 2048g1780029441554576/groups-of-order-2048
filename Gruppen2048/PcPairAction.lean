module

public import Gruppen2048.PcPairSum
public import Gruppen2048.PcPairMove
public import Gruppen2048.PcLineLinear

/-!
# Linearität der Maskenübergänge über Paarmodelle

Ein Paarmodell realisiert zwei Masken durch dieselbe zentrale Erweiterung.
Paarmodelle lassen sich ohne Voraussetzung an das Wachstum addieren.
Daher genügen Belege für die Übergänge einer Basis. Alle Summen folgen
daraus, und die Liste darf anschließend auf die zulässigen Masken
eingeschränkt werden.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Paarmodelle für eine Basis liefern Paarmodelle für alle nichtleeren
Teilsummen. Weder die Gestalt der Gruppe noch die Zulässigkeit der
Zwischensummen wird benötigt. -/
theorem pairSums_models {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs) (qs : List LinePair)
    (hbase : ∀ q ∈ qs, PairModel rs xs ys q.1 q.2) :
    ∀ q ∈ pairSums qs, PairModel rs xs ys q.1 q.2 := by
  induction qs with
  | nil => intro q h; contradiction
  | cons a as ih =>
    rw [List.forall_mem_cons] at hbase
    have hs := ih hbase.2
    intro q h
    rw [pairSums] at h
    -- Die Summe liegt im Rest, ist das neue Paar oder enthält es als Summand.
    rcases List.mem_append.mp h with h | h
    · exact hs _ h
    rcases List.mem_cons.mp h with rfl | h
    · exact hbase.1
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact PairModel.add hbase.1 (hs v hv) hp hq hb

/-- Die Wirkung eines Erzeugerwechsels auf alle zulässigen Masken folgt aus
geprüften Übergängen einer Basis. Nur die Quellen der Basis müssen
zulässig sein; unzulässige Summen werden durch den Filter entfernt. -/
theorem lineAction_pairs {H : Type} [Group H] {rs : Code} {xs : List H}
    {p : List ℕ} {t : Code → ℕ → Bool} {g pre : Images} {ms : List LineMove}
    {qs ps : List LinePair} {vs : List ℕ} (hp : Presents rs xs)
    (hr : Ready p t rs) (hv : viable rs t = vs)
    (hg : quickMap rs rs g pre = true)
    (hm : ms.all (LineMove.valid rs g) = true) (he : ms.map (fun m => (m.src,m.dst)) = qs)
    (ht : qs.all (fun q => vs.contains q.1) = true)
    (hs : (pairSums qs).filter (fun q => vs.contains q.1) = ps) :
    LineAction rs g ps := by
  subst vs
  subst ps
  -- Die Bilder der Erzeuger erfüllen dieselbe Präsentation.
  obtain ⟨him,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hr.1 hg
  have hq := presents_substW hp rfl him hcov
  simp only [List.all_eq_true, List.contains_iff_mem] at ht
  -- Jeder geprüfte Basisübergang besitzt ein Paarmodell.
  have hbase : ∀ q ∈ qs, PairModel rs xs (substW xs g) q.1 q.2 := by
    intro q hmem
    have hsrc := ht q hmem
    rw [← he] at hmem
    obtain ⟨m,hm',rfl⟩ := List.mem_map.mp hmem
    exact LineMove.pairModel (m := m) (List.all_eq_true.mp hm m hm') hp hr.1
      (List.mem_filter.mp hsrc).1
  -- Die Summen erben die Modelle, der Filter wählt nur aus.
  apply lineAction_of_pairModels hp
  intro q hmem
  exact pairSums_models hp hq hr.1 qs hbase q (List.mem_filter.mp hmem).1

end Gruppen2048.PC.Mark
