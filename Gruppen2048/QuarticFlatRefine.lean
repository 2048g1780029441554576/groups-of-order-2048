module

public import Gruppen2048.QuarticFlatPlaneLift

/-! Reduce the normalized plane cocycle to its standard refinement. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

theorem form_normal (r : Vec 2) : Normal (form r) := by
  apply normal_bil
  · intro x y z; simp only [form,Pi.add_apply,add_mul,mul_add]; abel
  · intro x y z; simp only [form,Pi.add_apply,mul_add]; abel

theorem form_diag {f : Vec 2 → Vec 2 → F} (hf : Normal f)
    (hs : ∀ w v, f w v = det w v + f v w) : ∃ r, ∀ w, f w w = form r w w := by
  let u : Vec 2 := ![1,0]
  let v : Vec 2 := ![0,1]
  let r : Vec 2 := ![1 + f v v,1 + f u u]
  have hu : f u u = form r u u := by
    simp [r,form,u,← add_assoc,tensor_add_self]
  have hv : f v v = form r v v := by
    simp [r,form,v,← add_assoc,tensor_add_self]
  refine ⟨r,fun w => ?_⟩
  rcases plane_vectors u v w (fun h => one_ne_zero (congrFun h 0))
    (fun h => one_ne_zero (congrFun h 1)) (fun h => one_ne_zero (congrFun h 0))
    with rfl|rfl|rfl|rfl
  · rw [hf.left,(form_normal r).left]
  · exact hu
  · exact hv
  · let c : Cochain 2 1 := fun x y => fromField (f x y)
    have ha (x y z) : c x y + c (x+y) z = c y z + c x (y+z) := by
      simp only [c,← map_add,hf.assoc]
    have he := congrArg toField (pair_diag c ha (fun x => by simp [c,hf.left]) u v)
    simp only [pairPolar,c,map_add,toField_from] at he
    rw [he,hs u v,add_assoc (det _ _),tensor_add_self,add_zero,hu,hv]
    simp [u,v,form,det]
    ring

namespace Chart

variable {d : ℕ} {G : Type} [Group G] {a : Chart d G} {s : G}

structure Refined (a : Chart d G) (s : G) extends PlaneLift a s where
  r : Vec 2
  mul : ∀ w v, i w * i v = a.Z 0 (form r w v) * i (w+v)

theorem refine_plane (hs : a.C (a.X s) = 1) : Nonempty (Refined a s) := by
  obtain ⟨l⟩ := plane_lift hs
  obtain ⟨f,hf,hsym,hm⟩ := l.cocycle
  obtain ⟨r,hr⟩ := form_diag hf hsym
  obtain ⟨j,hj,h⟩ := hf.split (form_normal r) hr
  let i := fun w => a.Z 0 (j w) * l.i w
  refine ⟨⟨⟨hs,i,?_,?_,?_,?_⟩,r,?_⟩⟩
  · simp only [i,hj,l.zero,a.identity,one_mul]
  · intro w
    dsimp only [i]
    rw [a.xm,a.zx,l.x,zero_add]
  · intro w
    dsimp only [i]
    rw [a.left (a.zx _ _),a.zy,l.y,zero_add]
  · intro w
    dsimp only [i]
    rw [map_mul,a.rotate hs,l.turn,a.add_right,a.add_right,zero_add,add_zero,zero_add,add_zero,add_zero]
  · intro w v
    dsimp only [i]
    rw [mul_assoc,a.pass_right (l.inner w),hm,a.add_right,a.add_right,a.add_right]
    congr 2
    have hh := h w v
    have h1 := tensor_add_self (f w v)
    have h2 := tensor_add_self (form r w v)
    linear_combination -hh + h1 - h2

end Gruppen2048.Binary.Fourth.Flat.Chart
