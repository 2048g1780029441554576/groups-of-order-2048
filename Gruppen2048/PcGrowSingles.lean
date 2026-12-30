module

public import Gruppen2048.PcGrowRows
public import Gruppen2048.PcSingleCert

/-! Die geprüften Geradenbahnen liefern Startpunkte für alle breiteren Schichten. -/

@[expose] public section

namespace Gruppen2048.PC

theorem FlagCoverAt.afterSingles {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {k : ℕ}
    {vs : List ℕ} {as : Mark.LineTable} {z : BasisTree} {routes : List PlaneRoute}
    {rows dst : List (List ℕ)} {codes : List Code} {m : ℕ}
    (hk : 1 < k) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hv : viable rs t = vs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true) (hs : routes.map Prod.fst = singleBases vs)
    (hz : z.rows = rows) (hw : LayerRows t 1 rs rows codes)
    (hm : vs.all (masked m) = true) (ht : MaskTargets rs vs m rows dst) :
    FlagCoverAt p k rs dst := by
  have hp : FlagCoverAt p k rs (singleBases vs) :=
    FlagCoverAt.fromBasisCover (singleBases_cover _) hv (fun _ h => single_good h)
      (Nat.le_of_lt hk) hpos hr
  have h : FlagCoverAt p k rs rows := hp.mapTargets (FlagTargets.routes hr.1 ha hc hs hz)
  intro G _ _ hg hq
  exact h.afterRows hk hpos hr hv hw hm ht hg hq

end Gruppen2048.PC
