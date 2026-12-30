module
public import Gruppen2048.FlatLFlags
public import Gruppen2048.FlatLFixed

/-! Bestimmung aller vier Kernparameter bei einem Erzeugerwechsel. -/
@[expose] public section
namespace Gruppen2048.Flat.L.Data

open Binary Chain PC
open scoped commutatorElement
variable {d : ℕ} {a : Data d} {m : Move} {y : Vec d} {i : I}

structure Swap (a : Data d) (m : Move) (y : Vec d) (i : I) where
  p : Frame a.M 6
  c : Coord p i
  hw : p.w = a.j (W a.i m)
  hz : p.z = a.newZ m y
  hy : a.t y = Y m
  ok : enabled a.i m

namespace Swap
variable (b : Swap a m y i)

theorem map_R : b.c.map r = a.j (R a.i m) := by
  rw [b.c.map_r,Frame.r,b.hw,b.hz,a.bracket]
  simp only [newZ,b.hy,R]

variable [MoveFacts]
theorem map_V : b.c.map v = a.j v := by
  rw [← w_four i,map_pow,b.c.map_w,b.hw,← map_pow,((MoveFacts.verified _ _).2 b.ok).1]

include b in
theorem index : i = dest a.i m := by
  obtain ⟨_,he,hf,hg,_⟩ := (MoveFacts.verified _ _).2 b.ok
  apply index_of b.c.map b.c.inj
  · rw [b.map_V,b.c.map_z,b.hz,a.new_sq m y b.hy,← map_pow,he]
    simp [selectV,apply_ite a.j]
  · rw [b.map_R,b.c.map_w,b.hw,b.map_V,← map_commutatorElement,hf]
    simp [selectV,apply_ite a.j]
  · rw [b.map_R,b.c.map_z,b.hz,b.c.map_w,b.hw,a.bracket]
    simp only [newZ,b.hy,← map_inv,← map_mul,← map_pow,hg]

end Swap

variable [LayerFacts] [MoveFacts]

theorem swap (a : Data d) (m : Move) (y : Vec d) (hy : a.t y = Y m) (h : enabled a.i m) :
    Nonempty (Swap a m y (dest a.i m)) := by
  obtain ⟨hw,hz⟩ := pair_good a.i m
  obtain ⟨p,hp,hq⟩ := a.frame hw (g := a.newZ m y) hz (by simp only [newZ,hy,h.2])
  obtain ⟨i,⟨c⟩⟩ := coord p a.shape.plane_size
  let b : Swap a m y i := ⟨p,c,hp,hq,hy,h⟩
  exact b.index ▸ (show Nonempty (Swap a m y i) from ⟨b⟩)

namespace Swap
variable (b : Swap a m y (dest a.i m))

theorem read (k : K (dest a.i m)) (hk : oddZ k = false) :
    b.c.map k = a.j (readK a.i m (a.qval y) k) := by
  calc
    _ = b.c.map (w^(k.x.val%8)*r^(k.x.val/8%4)*(z^2)^(k.x.val/64)) :=
      congrArg b.c.map (words _ _ hk)
    _ = _ := by
      simp only [readK,map_mul,map_pow,b.c.map_w,b.hw,b.c.map_z,b.hz,b.map_R,
        a.new_sq m y b.hy]

end Swap
end Gruppen2048.Flat.L.Data
