module

public import Gruppen2048.QuarticFlatChoice

/-! The determinant and its four quadratic refinements in dimension two. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

def det (x y : Vec 2) : F := x 0 * y 1 + x 1 * y 0

def form (r x y : Vec 2) : F :=
  x 0 * y 1 + (1+r 1) * x 0 * y 0 + (1+r 0) * x 1 * y 1

theorem det_zero (x y : Vec 2) : det x y = 0 ↔ x = 0 ∨ y = 0 ∨ x = y := by
  simp only [det,funext_iff,Fin.forall_fin_two,Pi.zero_apply]
  generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d
  revert a b c d
  decide +kernel

theorem form_one (r x : Vec 2) : form r x x = 1 ↔ x ≠ 0 ∧ (r = 0 ∨ r = x) := by
  simp only [form,ne_eq,funext_iff,Fin.forall_fin_two,Pi.zero_apply]
  generalize r 0 = a, r 1 = b, x 0 = c, x 1 = d
  revert a b c d
  decide +kernel

theorem det_change (h : BasisChange 2) (x y : Vec 2) : det (h x) (h y) = det x y := by
  have he : det (h x) (h y) = 0 ↔ det x y = 0 := by simp [det_zero,h.map_eq_zero_iff]
  rcases scalar_cases (det x y) with q|q
  · exact (he.mpr q).trans q.symm
  exact ((scalar_cases _).resolve_left (by simp [he,q])).trans q.symm

theorem form_change (h : BasisChange 2) (r x : Vec 2) :
    form (h r) (h x) (h x) = form r x x := by
  have he : form (h r) (h x) (h x) = 1 ↔ form r x x = 1 := by simp [form_one,h.map_eq_zero_iff]
  rcases scalar_cases (form r x x) with q|q
  · exact ((scalar_cases _).resolve_right (by simp [he,q])).trans q.symm
  exact (he.mpr q).trans q.symm

theorem form_ext {r s : Vec 2} (he : ∀ x, form r x x = form s x x) : r = s := by
  have h := he ![1,0]
  have k := he ![0,1]
  simp [form] at h k
  funext i
  fin_cases i
  · exact k
  · exact h

theorem det_ext {x y : Vec 2} (he : ∀ w, det x w = det y w) : x = y := by
  funext i
  fin_cases i
  · simpa [det] using he ![0,1]
  · simpa [det] using he ![1,0]

namespace Point

variable {n : ℕ} {a c : Point n}

theorem det_eq (a : Point n) (x y : Vec 2) : a.polar x y = det x y := a.polar_eq x y

structure Align (a c : Point n) (g : BasisChange n) (h : BasisChange 2) : Prop where
  q : ∀ x, a.q.val x = c.q.val (g x)
  p : ∀ x, h (a.p x) = c.p (g x)
  r : h a.r = c.r

theorem align_iff (g : BasisChange n) (h : BasisChange 2) :
    (g,h) • a = c ↔ Align a c g h := by
  constructor
  · intro he
    refine ⟨(change_iff (g,1) a.q c.q).mp (congrArg Point.q he),?_,congrArg Point.r he⟩
    intro x
    have hh := LinearMap.congr_fun (congrArg Point.p he) (g x)
    change h (a.p (g.symm (g x))) = c.p (g x) at hh
    rwa [g.symm_apply_apply] at hh
  · intro he
    refine Point.ext ((change_iff (g,1) a.q c.q).mpr he.q) (LinearMap.ext fun v => ?_) he.r
    change h (a.p (g.symm v)) = c.p v
    rw [he.p,g.apply_symm_apply]

end Gruppen2048.Binary.Fourth.Flat.Point
