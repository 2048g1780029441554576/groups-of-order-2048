module

public import Gruppen2048.CubicFoldSlack

/-! Die Indizes der Paar- und Tripelgleichungen in den benötigten Dimensionen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

def tests (d : ℕ) : List Test :=
  (List.range d).flatMap fun i =>
    (List.range d).flatMap fun j =>
      if i = j then (List.range d).map (fun k => (i,i,k))
      else if i < j then ((List.range d).drop (j+1)).map (fun k => (i,j,k))
      else []

theorem tests_cover (d : ℕ) : Covers d (tests d) := by
  constructor
  · intro i j
    refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    rw [ite_eq_left rfl]
    exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩
  · intro i j k hij hjk
    have h : i.val < j.val := hij
    have g : j.val < k.val := hjk
    refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    refine List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,?_⟩
    rw [ite_eq_right h.ne,ite_eq_left h]
    refine List.mem_map.mpr ⟨k.val,?_,rfl⟩
    have hk : k.val - (j.val+1) < ((List.range d).drop (j.val+1)).length := by
      rw [List.length_drop,List.length_range]
      omega
    refine List.mem_iff_getElem.mpr ⟨_,hk,?_⟩
    rw [List.getElem_drop,List.getElem_range]
    omega

end Gruppen2048.Binary.Third.Pairing.Fold
