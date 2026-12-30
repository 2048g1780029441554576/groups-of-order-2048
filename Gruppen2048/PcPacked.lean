module

public import Gruppen2048.PcPairTests
public import Gruppen2048.PcParityFold
public import Gruppen2048.PcPairAction

/-!
# Gemeinsame Relationsprüfung für alle Basisrichtungen

Die unteren Bits der Belegung wählen die Hebungen der Erzeuger. Dahinter
folgen die beiden Masken. Jede Relation wird symbolisch ausgewertet. Für
jede Basisrichtung ist dann nur noch eine binäre Gleichung zu prüfen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

def packedRelations (ts : Tests) (ws : List ℕ) : Bool :=
  ts.all fun p => p.1.base == p.2.base &&
    ws.all fun w => !fastParity ((p.1.mask ^^^ p.2.mask) &&& w)

theorem packedRelations_holds {ts : Tests} {ws : List ℕ}
    (h : packedRelations ts ws = true) {w : ℕ} (hm : w ∈ ws) : Tests.holds w ts := by
  intro p hp
  obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  refine ⟨beq_iff_eq.mp hb, ?_⟩
  simpa [fastParity_spec] using (List.all_eq_true.mp ht w hm)

def packedPair (rs : Code) (w : ℕ) : LinePair :=
  let n := rs.length
  let m := liftSize rs
  ((w >>> n) % 2 ^ m, (w >>> (n+m)) % 2 ^ m)

def packedCheck (rs : Code) (g ws : List ℕ) (qs : List LinePair) : Bool :=
  decide (g.length = rs.length) && g.all (fun a => decide (a < 2 ^ rs.length)) &&
    (ws.map (packedPair rs) == qs) &&
    packedRelations (schecks (smul rs rs.length) rs (rs.length + liftSize rs) (simages g 0)) ws

theorem packedCheck_models {H : Type} [Group H] {rs : Code} {xs : List H} {g ws : List ℕ}
    {qs : List LinePair} (hp : Presents rs xs) (hq : Presents rs (substW xs g)) (hb : Bounded rs)
    (hc : packedCheck rs g ws qs = true) (q : LinePair) (hm : q ∈ qs)
    (hn : q.1 ∈ normalBits rs) : PairModel rs xs (substW xs g) q.1 q.2 := by
  simp only [packedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hl,ha⟩,he⟩,ht⟩ := hc
  rw [← he] at hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  exact pairModel_of_tests hp hq hb hn (simages_base g 0) (Tests.simages_bdd ha 0)
    ((simages_length g 0).trans hl) rfl rfl (packedRelations_holds ht hw)

theorem lineAction_packed {H : Type} [Group H] {rs : Code} {xs : List H}
    {p : List ℕ} {t : Code → ℕ → Bool} {g pre ws : Images}
    {qs ps : List LinePair} {vs : List ℕ} (hp : Presents rs xs)
    (hr : Ready p t rs) (hv : viable rs t = vs)
    (hg : quickMap rs rs g pre = true)
    (hm : packedCheck rs g ws qs = true)
    (ht : qs.all (fun q => vs.contains q.1) = true)
    (hs : (pairSums qs).filter (fun q => vs.contains q.1) = ps) :
    LineAction rs g ps := by
  subst vs
  subst ps
  obtain ⟨him,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hr.1 hg
  have hq := presents_substW hp rfl him hcov
  simp only [List.all_eq_true, List.contains_iff_mem] at ht
  have hbase := fun q h => packedCheck_models hp hq hr.1 hm q h (List.mem_filter.mp (ht q h)).1
  apply lineAction_of_pairModels hp
  intro q hmem
  exact pairSums_models hp hq hr.1 qs hbase q (List.mem_filter.mp hmem).1

end Gruppen2048.PC.Mark
