module

public import Gruppen2048.CubicExpand
public import Gruppen2048.CubicObstruction
public import Gruppen2048.CubicReorder
public import Gruppen2048.CubicSum

/-! Ein dreilinearer Ausdruck ist genau dann ein Korand, wenn sein
symmetrisierter Koeffizient auf jedem Paar (x,y) verschwindet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ} {f g : Cubic d h}

theorem IsTri.sorting (hf : IsTri f) : ∃ g, Sorting f g := by
  rw [hf.expand]
  apply sort_sum
  intro i
  apply sort_sum
  intro j
  apply sort_sum
  intro k
  obtain ⟨i',j',k',hij,hjk,he⟩ := sort_atom i j k (f (unit i) (unit j) (unit k))
  exact ⟨_,he,tri_atom _ _ _ _,ordered_atom hij hjk _⟩

theorem Equivalent.obstruction_eq (u : Equivalent f g) (hf : IsTri f)
    (hg : IsTri g) (x y : Vec d) : obstruction f x y = obstruction g x y := by
  have he := Boundary.vanish u (hf.add hg) x y
  rw [obstruction_add] at he
  exact add_right_cancel (he.trans (twice _).symm)

theorem boundary_iff_obstruction (hf : IsTri f) :
    Boundary f ↔ ∀ x y, obstruction f x y = 0 := by
  refine ⟨fun hb => hb.vanish hf, ?_⟩
  intro hz
  obtain ⟨g,he,hg,ho⟩ := hf.sorting
  have hz' (x y : Vec d) : obstruction g x y = 0 := (he.obstruction_eq hf hg x y).symm.trans (hz x y)
  have heq : g = 0 := hg.ext_zero (ho.coeff_zero hg hz')
  rw [he.boundary_iff,heq]
  exact Boundary.zero

end Gruppen2048.Binary.Third
