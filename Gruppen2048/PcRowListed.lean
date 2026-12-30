module

public import Gruppen2048.Pc2231BaseTools
public import Gruppen2048.PcLayerBuild

/-! Jeder Eintrag der Elternliste erfüllt den Wachstumstest. -/

@[expose] public section

namespace Gruppen2048.PC.TwoTwoThree

theorem row_of_listed {rs ss : Code} {bs vs : List ℕ} {ps : List (ℕ × List ℕ)}
    {t : Code → ℕ → Bool} {k : ℕ} (hv : viable rs t = vs) (hb : Bounded rs)
    (he : bs.length = k) (hc : listedCheck rs ss bs vs ps = true) :
    LayerRow t k rs bs ss := by
  refine LayerRow.of_check hb he ?_ (listed_sound hv hc)
  subst vs
  simp only [listedCheck, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  exact List.all_eq_true.mpr fun a ha => (List.mem_filter.mp (hc.2 a ha).1).2

end Gruppen2048.PC.TwoTwoThree
