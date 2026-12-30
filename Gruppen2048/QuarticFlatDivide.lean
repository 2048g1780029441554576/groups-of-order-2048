module

public import Gruppen2048.QuarticFlatCases

/-! Factor a quadratic vanishing on a hyperplane, including the radical row. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

theorem divide (a : Base d e) (f : Vec d → F) (p : Vec d → Vec d → F)
    (hp : ∀ x y, f (x+y) = f x + f y + p x y)
    (hl : ∀ x y z, p (x+y) z = p x z + p y z)
    (hz : ∀ x, a.C x = 0 → f x = 0) :
    ∃ l : Covec d, ∀ x, f x = a.C x * l x := by
  obtain ⟨w,_,hw⟩ := a.cosets
  let v := (w 1).2
  have hv : a.C v = 1 := hw 1
  let l := lineAdditive (fun x => p x v + a.C x * f v) (fun x y => by
    rw [hl,map_add,add_mul,add_add_add_comm])
  refine ⟨l,fun x => ?_⟩
  rcases scalar_cases (a.C x) with hx|hx
  · rw [hz x hx,hx,zero_mul]
  have he := hz (x+v) (by rw [map_add,hx,hv,tensor_add_self])
  rw [hp,add_assoc,add_comm (f v)] at he
  change f x = a.C x * (p x v + a.C x * f v)
  rw [hx,one_mul,one_mul,← add_zero (f x),← he,← add_assoc,tensor_add_self,zero_add]

theorem divide_row (a : Base d e) (L : Covec e)
    (hz : ∀ x, a.C x = 0 → L (quad a.S x) = 0) :
    ∃ l : Covec d, ∀ x, L (quad a.S x) = a.C x * l x := by
  refine a.divide _ (fun x y => L (cross a.S x y + cross a.S y x)) ?_ ?_ hz
  · intro x y
    rw [motion_quad_add,map_add,map_add]
  · intro x y z
    rw [cross_split_left,cross_split_right,add_add_add_comm,map_add]

namespace Single

variable (b : Single a j)

theorem low (hs : b.s = 0) {y} (hy : a.C y = 0) (hn : b.n y = 1) :
    ∃ l : Covec d, ∀ x, b.q x = a.C x * l x :=
  a.divide_row b.L fun _ => b.vanishes hs hy hn

theorem high (hs : b.s = 1) :
    ∃ l m : Covec d, ∀ x, b.q x = a.C x * l x + (m x * m x + b.n x * m x) := by
  obtain ⟨m,hm⟩ := b.of_square hs
  let f := fun x => b.q x + (m x + b.n x * m x)
  let p := fun x y => b.p x y + (b.n x * m y + b.n y * m x)
  have he (x y) : f (x+y) = f x + f y + p x y := by
    simp only [f,p,b.polar,map_add,add_mul,mul_add]; abel
  have hl (x y z) : p (x+y) z = p x z + p y z := by
    simp only [p,b.p_add,map_add,add_mul,mul_add]; abel
  obtain ⟨l,hh⟩ := a.divide f p he hl (fun x hx => by
    dsimp only [f]; rw [hm x hx,scalar_square,tensor_add_self])
  refine ⟨l,m,fun x => ?_⟩
  rw [← hh,scalar_square]
  dsimp only [f]
  rw [add_assoc,tensor_add_self,add_zero]

end Single

end Gruppen2048.Binary.Fourth.Flat.Base
