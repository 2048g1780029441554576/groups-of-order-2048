module

public import Gruppen2048.PcGrowStart
public import Gruppen2048.PcGrowMask
public import Gruppen2048.PcGrowPiece

/-! Die geprüfte Liste der zweidimensionalen Klassifikationen darf
zum Start einer Fahne in einer größeren Erweiterung dienen. -/

@[expose] public section

namespace Gruppen2048.PC

theorem FlagCoverAt.afterPlanes {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {k : ℕ}
    {vs : List ℕ} {as : Mark.LineTable} {z : BasisTree} {routes : List PlaneRoute}
    {rows dst : List (List ℕ)} {codes : List Code} {m : ℕ}
    (hk : 2 < k) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hv : viable rs t = vs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true) (hs : routes.map Prod.fst = planeBases vs)
    (hz : z.rows = rows) (hw : LayerRows t 2 rs rows codes)
    (hm : vs.all (masked m) = true) (ht : MaskTargets rs vs m rows dst) :
    FlagCoverAt p k rs dst := by
  have hp : FlagCoverAt p k rs (planeBases vs) :=
    FlagCoverAt.fromBasisCover (planeBases_cover _) hv (fun _ h => plane_good h)
      (Nat.le_of_lt hk) hpos hr
  have h : FlagCoverAt p k rs rows := hp.mapTargets (FlagTargets.routes hr.1 ha hc hs hz)
  have hgood : ∀ bs ∈ rows, GoodBasis 2 vs bs := by
    intro bs hb
    obtain ⟨ss,_,row⟩ := hw.forward hb
    refine ⟨row.length,fun a ha => ?_⟩
    rw [← hv]
    exact List.mem_filter.mpr ⟨row.normal a ha,List.all_eq_true.mp row.grows a ha⟩
  intro G _ _ hg hq
  exact h.viaMaskTargets hpos hr hv hm hk hgood ht hg hq

end Gruppen2048.PC
