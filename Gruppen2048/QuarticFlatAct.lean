module

public import Gruppen2048.QuarticFlatRefine

/-! The last component of the action on the plane is a linear form. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Chart.Refined

open Third

variable {d : ℕ} {G : Type} [Group G] {a : Chart d G} {s : G}
variable (l : Refined a s)

def Acts (x : G) (f : Vec 2 → F) : Prop :=
  a.C (a.X x) = 0 ∧ ∀ w, x * l.i w = a.Z (det (a.P (a.X x)) w) (f w) * (l.i w * x)

variable {l} {x y : G} {f g : Vec 2 → F}

theorem Acts.unique (hx : l.Acts x f) (hy : l.Acts x g) (w) : f w = g w :=
  (a.inj (mul_right_cancel ((hx.2 w).symm.trans (hy.2 w)))).2

theorem Acts.mul (hx : l.Acts x f) (hy : l.Acts y g) :
    l.Acts (x*y) (fun w => f w + g w) := by
  refine ⟨by rw [a.xm,map_add,hx.1,hy.1,zero_add],fun w => ?_⟩
  rw [mul_assoc,hy.2,a.pass_right hx.1,← mul_assoc x,hx.2,mul_assoc,mul_assoc,a.add_right,
    a.xm,map_add,det_add,add_comm (det (a.P (a.X y)) w),add_comm (g w)]

theorem Acts.add (hx : l.Acts x f) (v w) : f (v+w) = f v + f w := by
  have he := mul_assoc x (l.i v) (l.i w)
  rw [hx.2,mul_assoc,mul_assoc,hx.2,a.pass_right (l.inner v),a.add_right,
    ← mul_assoc (l.i v),l.mul,mul_assoc,a.add_right,a.pass_right hx.1,
    hx.2,a.add_right] at he
  have h := (a.inj (mul_right_cancel he)).2
  rw [add_comm (form _ _ _)] at h
  exact (add_right_cancel h).symm

theorem represented {f : Vec 2 → F} (hf : ∀ v w, f (v+w) = f v + f w) :
    ∃ u, ∀ w, f w = det u w := by
  let v : Vec 2 := ![1,0]
  let w : Vec 2 := ![0,1]
  refine ⟨![f w,f v],fun x => ?_⟩
  rcases plane_vectors v w x (fun h => one_ne_zero (congrFun h 0))
    (fun h => one_ne_zero (congrFun h 1)) (fun h => one_ne_zero (congrFun h 0))
    with rfl|rfl|rfl|rfl
  · simpa [det,tensor_add_self] using hf 0 0
  · simp [det,v]
  · simp [det,w]
  · rw [hf,det_add']; simp [det,v,w]

variable (l)

theorem acts_plane (u) : l.Acts (l.i u) (det u) := by
  refine ⟨l.inner u,fun w => ?_⟩
  rw [l.commute,l.x,map_zero,show det 0 w = 0 by simp [det]]

theorem acts_tail (z t) : l.Acts (a.Z z t) 0 := by
  refine ⟨by rw [a.zx,map_zero],fun w => ?_⟩
  rw [a.zx,map_zero,show det 0 w = 0 by simp [det],Pi.zero_apply,a.identity,one_mul,
    a.pass (l.inner w)]

theorem centered (v) (hv : a.C v = 0) : ∃ u, a.X u = v ∧ l.Acts u 0 := by
  obtain ⟨u,hx,_⟩ := a.onto v 0
  have he (w) : ∃ t, u * l.i w = a.Z (det (a.P (a.X u)) w) t * (l.i w * u) := by
    simpa only [l.y] using a.mixed u (l.i w) (l.x w)
  choose f hf using he
  have hu : l.Acts u f := ⟨hx ▸ hv,hf⟩
  obtain ⟨w,hw⟩ := represented hu.add
  refine ⟨l.i w * u,by rw [a.xm,l.x,hx,zero_add],?_⟩
  have hh := (l.acts_plane w).mul hu
  rwa [show (fun v => det w v + f v) = 0 by funext v; rw [hw,tensor_add_self]; rfl] at hh

theorem discrepancy {x y : G} (h : a.X x = a.X y) :
    ∃ w z t, x = a.Z z t * (l.i w * y) := by
  let w := a.Y x + a.Y y
  obtain ⟨z,t,hz⟩ := a.fibres (u := x) (v := l.i w * y)
    (by rw [a.xm,l.x,zero_add,h]) (by rw [a.left (l.x _),l.y,show w = a.Y x + a.Y y from rfl,
      add_assoc,twice,add_zero])
  exact ⟨w,z,t,hz⟩

theorem same {x y : G} (hx : l.Acts x 0) (hy : l.Acts y 0) (he : a.X x = a.X y) :
    ∃ z t, x = a.Z z t * y := by
  obtain ⟨w,z,t,h⟩ := l.discrepancy he
  subst x
  have hh := (l.acts_tail z t).mul ((l.acts_plane w).mul hy)
  have hw : w = 0 := det_ext fun v => by simpa [det] using hh.unique hx v
  exact ⟨z,t,by rw [hw,l.zero,one_mul]⟩

end Gruppen2048.Binary.Fourth.Flat.Chart.Refined
