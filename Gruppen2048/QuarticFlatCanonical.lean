module

public import Gruppen2048.QuarticFlatLift

/-! Final scalar correction and collection of an inner product in standard coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Chart

open Third

variable {n : ℕ} {G : Type} [Group G] {a : Chart (n+1) G} {s : G}
variable {l : Split a s}

theorem canonical (l : Split a s) :
    ∃ (q : AllMaps n 1) (f : Lift l), ∀ x y, f.u x * f.u y =
      a.Z (form l.r (l.p x) (l.p y)) ((l.point q).level x y) * f.u (x+y) := by
  obtain ⟨f⟩ := lift_exists l
  obtain ⟨c,hc,hm⟩ := f.cocycle
  obtain ⟨q,hq⟩ := hc.quad
  obtain ⟨j,hj,h⟩ := hc.split (l.point q).level_normal (fun x => by
    rw [Point.level_diag,hq]; rfl)
  let u := fun x => a.Z 0 (j x) * f.u x
  have ha (x) : l.Acts (u x) 0 := by
    have hh := (l.acts_tail 0 (j x)).mul (f.act x)
    simp only [Pi.zero_apply,zero_add] at hh
    exact hh
  refine ⟨q,⟨u,?_,?_,ha,?_⟩,?_⟩
  · simp only [u,hj,f.zero,a.identity,one_mul]
  · intro x
    dsimp only [u]
    rw [a.xm,a.zx,f.top,zero_add]
  · intro x
    dsimp only [u]
    rw [map_mul,a.rotate l.outer,f.turn,a.pass_right (l.inner _),a.add_right,a.add_right]
    simp only [add_zero,zero_add]
  · intro x y
    dsimp only [u]
    rw [mul_assoc,a.pass_right (f.inner x),hm,a.add_right,a.add_right,a.add_right]
    simp only [zero_add,add_zero]
    congr 2
    have h1 := tensor_add_self (c x y)
    have h2 := tensor_add_self ((l.point q).level x y)
    linear_combination -(h x y) + h1 - h2

namespace Lift

variable (f : Lift l) (q : AllMaps n 1)

def pack (u : (l.point q).Kernel) := a.Z u.z u.t * (l.i u.w * f.u u.x)

theorem pack_top (u) : a.X (f.pack q u) = l.E u.x := by
  rw [pack,a.xm,a.zx,a.xm,l.x,f.top,zero_add,zero_add]

theorem pack_inj (u) (hu : f.pack q u = 1) : u = 1 := by
  have hx : u.x = 0 := l.einj (by rw [← f.pack_top q,hu,a.x1,map_zero])
  rw [pack,hx,f.zero,mul_one] at hu
  have hw := congrArg a.Y hu
  rw [a.left (a.zx _ _),a.zy,l.y,zero_add,a.y1] at hw
  rw [hw,l.zero,mul_one] at hu
  have hh := a.inj (hu.trans a.identity.symm)
  exact Point.Kernel.ext hx hw hh.1 hh.2

theorem pack_mul
    (hm : ∀ x y, f.u x * f.u y =
      a.Z (form l.r (l.p x) (l.p y)) ((l.point q).level x y) * f.u (x+y))
    (u v) : f.pack q (u*v) = f.pack q u * f.pack q v := by
  have hi : a.C (a.X (l.i u.w * f.u u.x)) = 0 := by rw [a.xm,l.x,zero_add,f.inner]
  change f.pack q (Point.Kernel.product u v) = _
  rw [pack,pack,pack,mul_assoc,a.pass_right hi,f.collect,hm,a.pass_right (l.inner _)]
  simp only [a.add_right,Point.Kernel.product,Point.det_eq]
  change a.Z (u.z+v.z+det (l.p u.x) v.w+form l.r (l.p u.x) (l.p v.x))
    (u.t+v.t+form l.r u.w v.w+(l.point q).level u.x v.x) * _ = _
  congr 2 <;> abel

theorem pack_turn (u) :
    f.pack q ((l.point q).auto (a.P (a.X s)) u) = MulAut.conj s (f.pack q u) := by
  change f.pack q ((l.point q).turn (a.P (a.X s)) u) = _
  rw [pack,pack,map_mul,map_mul,a.rotate l.outer,l.turn,f.turn,mul_assoc (a.Z _ 0),
    a.pass_right (l.inner _),← mul_assoc (l.i _),l.mul,mul_assoc (a.Z 0 _)]
  simp only [a.add_right,Point.turn,Point.det_eq,zero_add,add_zero]
  change a.Z (u.z+det (a.P (a.X s)) u.w+form l.r (l.p u.x) (l.p u.x))
    (u.t+u.z+form l.r u.w (l.p u.x)) * (l.i (u.w+l.p u.x) * f.u u.x) = _
  congr 2; abel

end Gruppen2048.Binary.Fourth.Flat.Chart.Lift
