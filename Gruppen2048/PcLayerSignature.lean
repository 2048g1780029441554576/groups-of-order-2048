module

public import Gruppen2048.PcLayerPairs
public import Gruppen2048.PcLayerAbelian
public import Gruppen2048.PcLayerDistinctSquares
public import Gruppen2048.PcPowerTable
public import Gruppen2048.PcRoutes
public import Mathlib.Data.List.Forall2

/-!
# Unterscheidung der Vertreter des Profils [2,2,2,2,3]

Die Tabellen liefern die Anzahl der Elemente mit Quadrat eins, die
Anzahl verschiedener Quadrate und die Anzahl der Paare mit x² = y⁴.
Hinzu kommt die Existenz eines Bildes der Ordnung 32 in der zyklischen
Gruppe dieser Ordnung. Alle vier Angaben beziehen sich direkt auf die
dargestellte Gruppe und sind unabhängig von der Wahl der Erzeuger.
-/

@[expose] public section

namespace Gruppen2048.PC

abbrev LayerSig := List ℕ × Bool

def layerNumbers (q v : List ℕ) : List ℕ :=
  [8 * (q.filter (· == 0)).length, q.eraseDups.length, 64 * pairCount q v]

def LayerSignature (rs : Code) (a : LayerSig) : Prop :=
  ∀ {G : Type} [Group G], HasCode G rs →
    [Nat.card {x : G // x ^ 2 = 1}, Nat.card (Set.range (fun x : G => x ^ 2)),
      Nat.card {p : G × G // p.1 ^ 2 = p.2 ^ 4}] = a.1 ∧ (abelianFlag G ↔ a.2 = true)

/-- Die vier Angaben folgen aus den geprüften Tabellen und dem Test
auf das zyklische Bild. -/
theorem layerSignature_of {rs : Code} {q v : List ℕ} {a : LayerSig} (hb : Bounded rs)
    (ht : powerCheck rs q v = true) (hn : layerNumbers q v = a.1)
    (ha : abelianCheck rs a.2 = true) : LayerSignature rs a := by
  rintro G _ ⟨xs,hp⟩
  obtain ⟨hlen,hterm,hq,hv,hq',hv'⟩ := powerCheck_sound hp hb ht
  refine ⟨?_,abelianCheck_sound hp hb ha⟩
  have hc : Nat.card {p : G × G // p.1 ^ 2 = p.2 ^ 4} = 64 * pairCount q v :=
    hp.pair_count hb hlen hterm (m := 2) hq hv hq' hv'
  rw [powerCheck_one hp hb ht,hp.distinct_squares hb hlen hterm hq hq',hc]
  exact hn

theorem LayerSignature.eq_of_hasCode {G : Type} [Group G] {rs ss : Code} {a b : LayerSig}
    (hr : LayerSignature rs a) (hs : LayerSignature ss b)
    (hp : HasCode G rs) (hq : HasCode G ss) : a = b := by
  obtain ⟨hn,ha⟩ := hr hp
  obtain ⟨hm,hb⟩ := hs hq
  exact Prod.ext (hn.symm.trans hm) (Bool.eq_iff_iff.mpr (ha.symm.trans hb))

/-- Verschiedene Signaturen schließen gemeinsame Realisierungen aus. -/
theorem layerSignature_apart {cs : List Code} {ds : List LayerSig}
    (hd : List.Forall₂ LayerSignature cs ds) (hn : ds.Nodup) :
    cs.Pairwise Apart := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij G _ hp hq
  have hi' : i < ds.length := hd.length_eq ▸ hi
  have hj' : j < ds.length := hd.length_eq ▸ hj
  have hne := List.pairwise_iff_getElem.mp (show ds.Pairwise (· ≠ ·) from hn) i j hi' hj' hij
  exact hne (LayerSignature.eq_of_hasCode (hd.get hi hi') (hd.get hj hj') hp hq)

/-- Die für die abschließende Zählung benötigte Verschiedenheit. -/
theorem layerSignature_distinct {cs : List Code} {ds : List LayerSig}
    (hd : List.Forall₂ LayerSignature cs ds) (hn : ds.Nodup) :
    cs.Pairwise (DistinctAt [2,2,2,2,3]) := by
  apply (layerSignature_apart hd hn).imp
  intro r s ha G _ _ _ hp hq
  exact ha hp hq

end Gruppen2048.PC
