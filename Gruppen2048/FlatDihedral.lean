module

public import Gruppen2048.FlatAbelian

/-! Die Wirkung auf P₃. Das Quadrat einer Drehung ist die Inversion.
Jedes Element mit verschiedenen Zeichen wirkt als Spiegelung und
kehrt die gewählte Drehung um. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] [Finite G] {n : ℕ}

namespace Axes
variable (p : Axes G) {w : G}

theorem a_conj (hw : w ∈ series G 1) (g : G) : p.a (g*w*g⁻¹) = p.a w := by
  have hc : ⁅g,w⁆ ∈ series G 2 := by
    rw [← inv_mem_iff,commutatorElement_inv]
    exact br_mem hw g
  rw [show g*w*g⁻¹ = ⁅g,w⁆*w by simp [commutatorElement_def,mul_assoc],
    p.a_mul (series_antitone (by decide : 1 ≤ 2) hc) hw,p.a_zero hc,zero_add]

theorem a_br (x y : G) : p.a ⁅x,y⁆ = p.C x * p.A y + p.C y * p.A x := by
  have hc : ⁅x,y⁆ ∈ series G 1 := br_mem (i := 0) (by rw [series_zero]; exact Subgroup.mem_top _) y
  have hd := (inferInstance : (series G 1).Normal).conj_mem _ hc y⁻¹
  rw [inv_inv] at hd
  have he := p.a_sq (y*x)
  have hy : y^2 ∈ series G 1 := pow_mem_series y 1
  have hx : x^2 ∈ series G 1 := pow_mem_series x 1
  have hh : p.a (y⁻¹*⁅x,y⁆*y) = p.a ⁅x,y⁆ := by simpa using p.a_conj hc y⁻¹
  rw [mul_sq_eq,p.a_mul (mul_mem hy hd) hx,p.a_mul hy hd,hh,p.a_sq,p.a_sq,p.C_mul,p.A_mul] at he
  linear_combination he

end Axes

namespace Frame

variable (p : Frame G n) {x y : G}

theorem w_comm (hx : x ∈ series G 3) : Commute x p.w := by
  have hrw : Commute (p.r^2) p.w := by
    rw [← commutatorElement_eq_one_iff_commute,sq_br,show ⁅p.r,p.w⁆ = p.c⁻¹ by rw [c,commutatorElement_inv],
      (p.top_comm p.deep p.r).inv_left.commutator_eq,inv_pow]
    rw [p.top_sq p.deep,inv_one,one_mul]
  exact p.toTower.commute_span (MonoidHom.id G) p.w (by decide : 2 ≤ 3) p.hs p.ns
    (p.s _ p.hr) p.nv ((Commute.refl _).pow_left 2) hrw x hx

theorem trivial (hx : x ∈ series G 3) (hy : y ∈ series G 1) (ha : p.toAxes.a y = 0) :
    Commute x y := by
  rcases casesF (p.toAxes.b y) with hb|hb
  · have h : p.toAxes.b (p.w*y) = 1 := by rw [p.toAxes.b_mul p.hw hy,p.bw,hb,add_zero]
    have a : p.toAxes.a (p.w*y) = 0 := by rw [p.toAxes.a_mul p.hw hy,p.aw,ha,add_zero]
    let q : Frame G n := ⟨p.toTower,p.w*y,mul_mem p.hw hy,a,h⟩
    have hc : Commute x (p.w*y) := q.w_comm hx
    simpa only [inv_mul_cancel_left] using (p.w_comm hx).inv_right.mul_right hc
  · let q : Frame G n := ⟨p.toTower,y,hy,ha,hb⟩
    exact q.w_comm hx

theorem negative (hx : x ∈ series G 3) (hy : y ∈ series G 1) (ha : p.toAxes.a y = 1) :
    y*x*y⁻¹ = x⁻¹ := by
  have hz : p.z^2 ∈ series G 1 := pow_mem_series p.z 1
  have ha' : p.toAxes.a (y*p.z^2) = 0 := by
    rw [p.toAxes.a_mul hy hz,ha,p.toAxes.a_z,twice]
  have hc := (p.trivial hx (mul_mem hy hz) ha').symm
  have hh : y*p.z^2*x*(y*p.z^2)⁻¹ = x := by rw [hc.eq,mul_inv_cancel_right]
  have he : y*x⁻¹*y⁻¹ = x := by
    rw [← p.invert hx]
    simpa [mul_assoc] using hh
  simpa [mul_assoc] using congrArg Inv.inv he

theorem square_action (g : G) (hx : x ∈ series G 3) :
    g^2*x*(g^2)⁻¹ = if p.toAxes.C g * p.toAxes.A g = 0 then x else x⁻¹ := by
  have hh : g^2 ∈ series G 1 := pow_mem_series g 1
  rw [← p.toAxes.a_sq]
  rcases casesF (p.toAxes.a (g^2)) with h|h
  · rw [ite_eq_left h,(p.trivial hx hh h).symm.eq,mul_inv_cancel_right]
  · rw [h,ite_eq_right one_ne_zero]; exact p.negative hx hh h

theorem reflection (g : G) (hg : p.toAxes.C g ≠ p.toAxes.A g) (hx : x ∈ series G 3) :
    (g^2*x*(g^2)⁻¹ = x) ∧
    (g*p.z*x*(g*p.z)⁻¹ = p.z⁻¹*g*x*(p.z⁻¹*g)⁻¹) := by
  have hh : p.toAxes.C g * p.toAxes.A g = 0 ∧ p.toAxes.a ⁅g,p.z⁆ = 1 := by
    rw [p.toAxes.a_br,p.toAxes.A_z,p.toAxes.C_z]
    rcases casesF (p.toAxes.C g) with h|h <;> rcases casesF (p.toAxes.A g) with k|k <;>
      simp [h,k] at hg ⊢
  refine ⟨by rw [p.square_action _ hx,ite_eq_left hh.1],?_⟩
  have he : ⁅g,p.z⁆ ∈ series G 1 :=
    br_mem (i := 0) (by rw [series_zero]; exact Subgroup.mem_top _) _
  have hy := (inferInstance : (series G 3).Normal).conj_mem _ hx (p.z*g)
  have ht := (p.negative hy he hh.2).trans (p.invert hy).symm
  have hc := (p.top_comm p.fourth (g*x*g⁻¹)).eq
  calc g*p.z*x*(g*p.z)⁻¹ = p.z^2*(p.z*g*x*(p.z*g)⁻¹)*(p.z^2)⁻¹ := by
         rw [← ht,commutatorElement_def]; group
       _ = p.z⁻¹ * (p.z^4 * (g*x*g⁻¹)) * (p.z^4)⁻¹ * p.z := by group
       _ = p.z⁻¹*g*x*(p.z⁻¹*g)⁻¹ := by rw [hc]; group

end Frame
end Gruppen2048.Flat
