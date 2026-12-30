module

public import Gruppen2048.QuarticFlatAct

/-! Recover the square of the outer lift and its action on centered elements. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Chart.Refined

open Third

variable {d : ℕ} {G : Type} [Group G] {a : Chart d G} {s : G}
variable (l : Refined a s)

theorem root : ∃ t, s*s = a.Z 0 t * l.i (a.P (a.X s)) := by
  obtain ⟨z,t,h⟩ := a.fibres (u := s*s) (v := l.i (a.P (a.X s)))
    (by rw [a.xm,twice,l.x]) (by
      rw [a.ym,twice,zero_add,l.y]
      change quad a.S _ = _
      rw [a.diag,l.outer,one_smul])
  have he := congrArg (MulAut.conj s) h
  have hh : MulAut.conj s s = s := by rw [MulAut.conj_apply,mul_inv_cancel_right]
  rw [map_mul,hh,h,map_mul,a.rotate l.outer,l.turn,det_diag,a.identity,one_mul] at he
  have hz := (a.inj (mul_right_cancel he)).2
  obtain rfl : z = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
  exact ⟨t,h⟩

theorem twice_turn {u} (hu : l.Acts u 0) :
    MulAut.conj s (MulAut.conj s u) = a.Z (det (a.P (a.X s)) (a.P (a.X u))) 0 * u := by
  obtain ⟨t,ht⟩ := l.root
  rw [← MulAut.mul_apply,← map_mul,MulAut.conj_apply,mul_inv_eq_iff_eq_mul,ht,
    mul_assoc,mul_assoc,a.pass_right hu.1,hu.2,Pi.zero_apply,a.add_right,a.add_right,
    det_swap (a.P (a.X u)),zero_add,add_zero,add_zero,tensor_add_self]

theorem turn_value {u} (hu : l.Acts u 0) {m : F}
    (hm : MulAut.conj s u = a.Z m 0 * (l.i (a.P (a.X u)) * u)) :
    m = form l.r (a.P (a.X u)) (a.P (a.X u)) := by
  have he := l.twice_turn hu
  rw [hm,map_mul,a.rotate l.outer,map_mul,l.turn,hm,mul_assoc (a.Z _ 0),
    a.pass_right (l.inner _),← mul_assoc (l.i _),l.mul,twice,l.zero,mul_one,
    a.add_right,a.add_right,a.add_right] at he
  have hh := (a.inj (mul_right_cancel he)).2
  simp only [zero_add,add_zero] at hh
  exact add_right_cancel (hh.trans (tensor_add_self _).symm)

theorem normalized (v : Vec d) (hv : a.C v = 0) :
    ∃ u, a.X u = v ∧ l.Acts u 0 ∧
      MulAut.conj s u = a.Z (form l.r (a.P v) (a.P v)) 0 * (l.i (a.P v) * u) := by
  obtain ⟨x,hx,h⟩ := l.centered v hv
  obtain ⟨m,t,hm⟩ := a.fibres (u := s*x) (v := l.i (a.P v) * (x*s))
    (by rw [a.xm,a.xm (l.i _),a.xm,l.x,zero_add,add_comm])
    (by rw [a.cross_swap l.outer h.1,a.left (l.x _),l.y,hx])
  have hr : MulAut.conj s x = a.Z m t * (l.i (a.P v) * x) := by
    rw [MulAut.conj_apply,hm,mul_assoc,mul_assoc,mul_inv_cancel_right]
  let u := a.Z t 0 * x
  have hu : a.X u = v := by rw [show u = a.Z t 0 * x from rfl,a.xm,a.zx,hx,zero_add]
  have ha : l.Acts u 0 := by
    have hh := (l.acts_tail t 0).mul h
    simp only [Pi.zero_apply,zero_add] at hh
    exact hh
  have hb : MulAut.conj s u = a.Z m 0 * (l.i (a.P (a.X u)) * u) := by
    rw [hu]
    dsimp only [u]
    rw [map_mul,a.rotate l.outer,hr,a.pass_right (l.inner _),a.add_right,a.add_right,
      zero_add,tensor_add_self,zero_add,add_comm t]
  have he := l.turn_value ha hb
  rw [he,hu] at hb
  exact ⟨u,hu,ha,hb⟩

end Gruppen2048.Binary.Fourth.Flat.Chart.Refined
