module

public import Gruppen2048.CubicRouteSound
public import Gruppen2048.CubicPlanePack

/-! Die Reihenfolge der Paare ist bereits durch die Matrix festgelegt.
Im Zertifikat steht deshalb nur, wie jedes Paar aus einem Vertreter
entsteht. Die Zuordnung wird vollständig im Kernel nachgeprüft. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Route

def fill (moves : List Move) (tab : List Entry) (depth width : ℕ) :
    List Point → ℕ → List Row
  | [], _ => []
  | p :: ps, data =>
    let z := data % 2^width
    (p,tab[z % tab.length]!,Plane.unpackWalk moves.length depth (z / tab.length)) ::
      fill moves tab depth width ps (data >>> width)

theorem fill_points (moves : List Move) (tab : List Entry) (depth width : ℕ)
    (ps : List Point) (data : ℕ) :
    (fill moves tab depth width ps data).map Prod.fst = ps := by
  induction ps generalizing data with
  | nil => rfl
  | cons p ps ih => rw [fill,List.map_cons,ih]

def seedCheck (d m k : ℕ) (ps : Places) (gs : List ℕ) (tab : List Entry) : Bool :=
  tab.all fun a => admissible d gs a.1 && lineCell d m k ps gs a.1.1 a.1.2 == a.2

theorem seedCheck_ok {d m k : ℕ} {ps : Places} {gs : List ℕ} {tab : List Entry}
    (h : seedCheck d m k ps gs tab = true) : validTab d m k ps gs tab := by
  intro a ha
  have hh := List.all_eq_true.mp h a ha
  simpa only [Bool.and_eq_true,beq_iff_eq] using hh

def checkedRows (d : ℕ) (gs : List ℕ) (moves : List Move) (tab : List Entry)
    (depth width data n : ℕ) : Bool :=
  let rs := fill moves tab depth width (linePairs d gs) data
  parts d gs moves tab rs && cost rs == n

theorem packed {d m k : ℕ} {ps : Places} {xs gs : List ℕ} {moves : List Move}
    {tab : List Entry} {depth width data n : ℕ} (hp : GoodPlaces d m ps)
    (hx : GoodMatrix d xs) (hg : dualCheck d xs gs = true) (hk : k ≤ 4)
    (hm : moves.all (goodMove d xs) = true) (ht : validTab d m k ps gs tab)
    (hr : checkedRows d gs moves tab depth width data n = true) :
    Intrinsic.lineSum (e := k+2) (by omega) (decode d xs) = n := by
  simp only [checkedRows,Bool.and_eq_true,beq_iff_eq] at hr
  exact certify hp hx hg hk hm ht hr.1 (fill_points _ _ _ _ _ _) hr.2

end Gruppen2048.Binary.Third.Pairing.Route
