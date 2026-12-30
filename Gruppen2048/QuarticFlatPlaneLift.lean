module

public import Gruppen2048.QuarticFlatChart

/-! Choose plane lifts whose conjugation by the outer element has no last component. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Chart

open Third

variable {d : ℕ} {G : Type} [Group G] {a : Chart d G} {s : G}

structure PlaneLift (a : Chart d G) (s : G) where
  outer : a.C (a.X s) = 1
  i : Vec 2 → G
  zero : i 0 = 1
  x : ∀ w, a.X (i w) = 0
  y : ∀ w, a.Y (i w) = w
  turn : ∀ w, MulAut.conj s (i w) = a.Z (det (a.P (a.X s)) w) 0 * i w

theorem plane_lift (hs : a.C (a.X s) = 1) : Nonempty (PlaneLift a s) := by
  have he (w : Vec 2) : ∃ v, (w = 0 → v = 1) ∧ a.X v = 0 ∧ a.Y v = w ∧
      MulAut.conj s v = a.Z (det (a.P (a.X s)) w) 0 * v := by
    by_cases hw : w = 0
    · subst w
      exact ⟨1,fun _ => rfl,a.x1,a.y1,by simp [det,a.identity]⟩
    obtain ⟨u,hx,hy⟩ := a.onto 0 w
    obtain ⟨t,ht⟩ := a.mixed s u hx
    have hh : MulAut.conj s u = a.Z (det (a.P (a.X s)) w) t * u := by
      rw [MulAut.conj_apply,ht,hy,mul_assoc,mul_inv_cancel_right]
    refine ⟨a.Z t 0 * u,fun h => absurd h hw,by rw [a.xm,a.zx,hx,add_zero],
      by rw [a.left (a.zx _ _),a.zy,zero_add,hy],?_⟩
    rw [map_mul,a.rotate hs,hh,a.add_right,a.add_right,zero_add,zero_add,tensor_add_self,add_comm t]
  choose i h using he
  exact ⟨⟨hs,i,(h 0).1 rfl,fun w => (h w).2.1,fun w => (h w).2.2.1,fun w => (h w).2.2.2⟩⟩

namespace PlaneLift

variable (l : PlaneLift a s)

theorem inner (w) : a.C (a.X (l.i w)) = 0 := by rw [l.x,map_zero]

theorem commute (w v) : l.i w * l.i v = a.Z 0 (det w v) * (l.i v * l.i w) := by
  rw [a.middle _ _ (l.x w) (l.x v),l.y,l.y]

theorem product (w v) : ∃ t, l.i w * l.i v = a.Z 0 t * l.i (w+v) := by
  obtain ⟨z,t,h⟩ := a.fibres (u := l.i w * l.i v) (v := l.i (w+v))
    (by rw [a.xm,l.x,l.x,l.x,zero_add]) (by rw [a.left (l.x _),l.y,l.y,l.y])
  have he := congrArg (MulAut.conj s) h
  rw [map_mul,map_mul,l.turn,l.turn,l.turn,a.rotate l.outer,mul_assoc,
    a.pass_right (l.inner w),a.add_right,h,a.add_right,a.add_right,det_add',
    zero_add,zero_add,add_zero,add_comm _ z] at he
  have hh := (a.inj (mul_right_cancel he)).2
  obtain rfl : z = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
  exact ⟨t,h⟩

theorem cocycle :
    ∃ f : Vec 2 → Vec 2 → F, Normal f ∧ (∀ w v, f w v = det w v + f v w) ∧
      ∀ w v, l.i w * l.i v = a.Z 0 (f w v) * l.i (w+v) := by
  choose f hf using l.product
  refine ⟨f,⟨?_,?_,?_⟩,?_,hf⟩
  · intro w
    have hh := hf 0 w
    rw [l.zero,one_mul,zero_add] at hh
    exact (a.inj ((mul_right_cancel (hh.symm.trans (one_mul _).symm)).trans a.identity.symm)).2
  · intro w
    have hh := hf w 0
    rw [l.zero,mul_one,add_zero] at hh
    exact (a.inj ((mul_right_cancel (hh.symm.trans (one_mul _).symm)).trans a.identity.symm)).2
  · intro w v u
    have he := mul_assoc (l.i w) (l.i v) (l.i u)
    rw [hf,hf v,mul_assoc,hf,a.pass_right (l.inner w),hf,a.add_right,a.add_right,
      add_assoc w] at he
    exact (a.inj (mul_right_cancel he)).2
  · intro w v
    have he := l.commute w v
    rw [hf,hf,a.add_right,add_comm v] at he
    exact (a.inj (mul_right_cancel he)).2

end Gruppen2048.Binary.Fourth.Flat.Chart.PlaneLift
