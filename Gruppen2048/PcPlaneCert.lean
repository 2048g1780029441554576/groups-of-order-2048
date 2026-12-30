module

public import Gruppen2048.PcBasisOrbit
public import Gruppen2048.PcPlaneReach
public import Gruppen2048.PcPlaneOrder

/-!
# Zählen nach Bahnen zweidimensionaler Maskenräume

Jede zulässige Ebene wird durch einen Weg einem Vertreter zugeordnet.
Für die umgekehrte Schranke wird eine abgeschlossene Menge geprüft,
die den Vertreter enthält. Dessen Schlüssel ist der größte in der
Menge. Die Vertreter selbst sind streng aufsteigend geordnet.
-/

@[expose] public section

namespace Gruppen2048.PC

open Mark

abbrev PlaneOrbit := List ℕ × List Lines

def planeOrbitCheck (vs : List ℕ) (as : LineTable) (o : PlaneOrbit) : Bool :=
  orderedPlane o.1 && ((combos o.1).tail.all (vs.contains ·)) &&
    trapped vs as o.2 o.1 &&
      o.2.all (fun s => samePlaneList s && decide (planeKey s ≤ planeKey o.1))

variable {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {gs : Moves}
    {as small : LineTable} {vs bs ds : List ℕ} {z : BasisTree}
    {os : List PlaneOrbit} {rs' : List PlaneRoute}

theorem planeOrbit_good {ts : List Lines} (h : planeOrbitCheck vs small (bs,ts) = true) :
    GoodBasis 2 vs bs ∧ orderedPlane bs = true := by
  simp only [planeOrbitCheck, Bool.and_eq_true] at h
  have hb := h.1.1.1
  refine ⟨⟨?_,?_⟩,hb⟩
  · obtain ⟨_,_,rfl,_,_⟩ := orderedPlane_iff.mp hb
    rfl
  · intro a ha
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h.1.1.2 a ha)

theorem planeOrbit_mem (h : os.all (planeOrbitCheck vs small) = true)
    (hr : os.map Prod.fst = z.rows) (hb : bs ∈ z.rows) :
    ∃ ts, planeOrbitCheck vs small (bs,ts) = true := by
  rw [← hr] at hb
  obtain ⟨⟨b,ts⟩,ht,rfl⟩ := List.mem_map.mp hb
  exact ⟨ts,List.all_eq_true.mp h _ ht⟩

theorem Mark.Marked.planeBlock (hm : Marked p rs gs) (hr : Ready p t rs)
    (hpos : 0 < p.length) (hv : viable rs t = vs) (ha : LineActions rs gs as)
    (hsub : ∀ a ∈ as, a ∈ small) (hg : GoodActions rs small)
    (ho : os.all (planeOrbitCheck vs small) = true)
    (hz : os.map Prod.fst = z.rows) (hk : keyCheck z.rows = true)
    (he : rs'.map Prod.fst = planeBases vs) (hc : routesCheck z small rs' = true) :
    BasisBlock p 2 rs z.rows := by
  have hw : ∀ b ∈ z.rows, GoodBasis 2 vs b ∧ orderedPlane b = true := by
    intro b hb
    obtain ⟨ts,ht⟩ := planeOrbit_mem ho hz hb
    exact planeOrbit_good ht
  apply hm.basisBlock hr hpos hv (fun b hb => (hw b hb).1)
  · intro G _ b hb h
    rw [← he] at hb
    exact routesCheck_sound hm.bound hg hc hb h
  · subst vs
    apply List.pairwise_map.mpr
    apply (keyCheck_pairwise hk).imp_of_mem
    intro b d hb hd hlt
    obtain ⟨ts,ht⟩ := planeOrbit_mem ho hz hb
    unfold planeOrbitCheck at ht
    obtain ⟨ht',ht''⟩ := Bool.and_eq_true_iff.mp ht
    exact hm.basisApart hr hpos ha (hw _ hb).1 (hw _ hd).1
      (trapped_of_subset hsub (Bool.and_eq_true_iff.mp ht').2)
      (avoids_of_key ht'' (hw _ hd).2 hlt)

end Gruppen2048.PC
