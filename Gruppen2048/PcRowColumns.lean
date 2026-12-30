module

public import Gruppen2048.PcGrowthCols
public import Gruppen2048.PcFastLayer

/-! Die Liste zulässiger Masken kann in der Form ihrer Erzeuger
gespeichert werden. Die Gleichheit der Listen schließt die Reihenfolge ein. -/

@[expose] public section

namespace Gruppen2048.PC

theorem viable_of_columns {n k : ℕ} {rs : Code} {cs : List ℕ} {m : ℕ}
    (hb : Bounded rs) (hl : rs.length = n+k)
    (ht : (List.range k).all (fun j => directTerminal rs (n+j)) = true)
    (ha : Tests.aligned (extTests rs 0) = true)
    (hc : Plane.normalCols rs = cs) (hm : layerMask n k rs = m) :
    viable rs (growsLayer n k) = (combos cs).filter (fun a => a &&& m != 0) := by
  apply fastLayer_of_check hb hl ht
  rw [viable, Plane.normalBits_eq_ite, if_pos ha, hc, ← hm]
  rfl

end Gruppen2048.PC
