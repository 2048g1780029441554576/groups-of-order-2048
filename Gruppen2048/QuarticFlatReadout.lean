module

public import Gruppen2048.QuarticFlatSlack

/-! Read out one middle coordinate with a prescribed bilinear multiplication error on the kernel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e}

structure Readout (a : Base d e) (l : Covec e) (f : Vec d → Vec d → F) where
  u : a.Q → F
  middle : ∀ w, u (firstFactor a.S w) = l w
  mul : ∀ x y, a.c x = 0 → a.c y = 0 → u (x*y) = u x + u y + f x.2 y.2

theorem Readout.one {l f} (b : Readout a l f) : b.u 1 = 0 := (b.middle 0).trans (map_zero _)

theorem readout (a : Base d e) (l : Covec e) {f} (hf : Normal f)
    (hd : ∀ v, a.C v = 0 → l (quad a.S v) = f v v) : Nonempty (Readout a l f) := by
  obtain ⟨p,hp,he⟩ := a.proj_exists
  let k := fun x y => l (cross a.S (p x) (p y))
  have hk : Normal k := normal_bil
    (fun x y z => by dsimp only [k]; rw [map_add,cross_split_left,map_add])
    (fun x y z => by dsimp only [k]; rw [map_add,cross_split_right,map_add])
  have hg : Normal (fun x y => f (p x) (p y)) :=
    ⟨fun x => by rw [map_zero,hf.left],fun x => by rw [map_zero,hf.right],
     fun x y z => by rw [map_add,map_add,hf.assoc]⟩
  obtain ⟨m,hm,hu⟩ := hk.split hg (fun v => hd _ (hp v))
  refine ⟨⟨fun x => l x.1 + m x.2,fun w => ?_,fun x y hx hy => ?_⟩⟩
  · change l w + m 0 = l w
    rw [hm,add_zero]
  · have hh := hu x.2 y.2
    dsimp only [k] at hh
    rw [he x.2 hx,he y.2 hy] at hh
    change l (x.1 + y.1 + cross a.S x.2 y.2) + m (x.2+y.2) =
      l x.1 + m x.2 + (l y.1 + m y.2) + f x.2 y.2
    rw [map_add,map_add,add_assoc,hh]
    abel

theorem readout_free (a : Base d e) (l : Covec e)
    (hd : ∀ v, a.C v = 0 → l (quad a.S v) = 0) : Nonempty (Readout a l (fun _ _ => 0)) :=
  a.readout l (zero_normal d) hd

theorem Readout.add {l} (b : Readout a l (fun _ _ => 0)) {x y} (hx : a.c x = 0)
    (hy : a.c y = 0) : b.u (x*y) = b.u x + b.u y :=
  (b.mul _ _ hx hy).trans (add_zero _)

theorem product_law (a : Base d e) (u v : a.Q → F) (hu : u 1 = 0) (hv : v 1 = 0)
    (ha : ∀ x y, a.c x = 0 → a.c y = 0 → u (x*y) = u x + u y)
    (hb : ∀ x y, a.c x = 0 → a.c y = 0 → v (x*y) = v x + v y) :
    a.Law (fun x y => u x * v y) := by
  refine ⟨fun x _ => by simp [hu],fun x _ => by simp [hv],fun x y z hx hy hz => ?_⟩
  dsimp only
  rw [ha x y hx hy,hb y z hy hz,add_mul,mul_add]; abel

end Gruppen2048.Binary.Fourth.Flat.Base
