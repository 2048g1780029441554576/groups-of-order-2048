module
public import Gruppen2048.FlatSCertPilot
public import Gruppen2048.FlatSTest0
public import Gruppen2048.FlatSTest1
public import Gruppen2048.FlatSTest2
public import Gruppen2048.FlatSTest3

@[expose] public section
namespace Gruppen2048.Flat.S

theorem checked (i : I) (m : Move) : Check i m := by
  fin_cases i
  · by_cases h : m.val < 11
    · exact test0_0 ⟨m.val,h⟩
    have hh := test0_0_rest ⟨m.val-11,by omega⟩
    have he : (⟨m.val-11+11,by omega⟩ : Move) = m := Fin.ext (by simp; omega)
    rw [← he]
    exact hh
  · exact test1_0 m
  · exact test2_0 m
  · exact test3_0 m

end Gruppen2048.Flat.S
