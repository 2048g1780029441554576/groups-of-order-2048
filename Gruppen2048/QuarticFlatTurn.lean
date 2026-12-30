module

public import Gruppen2048.QuarticFlatKernel

/-! Conjugation by a lift of the nontrivial character value.
Its square is conjugation by the prescribed element of the plane. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third

variable {n : ℕ} (a : Point n) (b : Vec 2)

def root : a.Kernel := ⟨0,b,0,0⟩

def turn (u : a.Kernel) : a.Kernel :=
  ⟨u.x,u.w + a.p u.x,u.z + a.polar b u.w + a.plane (a.p u.x) (a.p u.x),
    u.t + u.z + a.plane u.w (a.p u.x)⟩

set_option maxHeartbeats 550000 in
theorem turn_mul (u v : a.Kernel) : a.turn b (u*v) = a.turn b u * a.turn b v := by
  change a.turn b (Kernel.product u v) = Kernel.product (a.turn b u) (a.turn b v)
  apply Kernel.ext
  · rfl
  · simp only [turn,Kernel.product,map_add]; abel
  · simp only [turn,Kernel.product,map_add,polar,plane_left,plane_right]
    abel
  · simp only [turn,Kernel.product,map_add,polar,plane_left,plane_right]
    ring_nf
    simp [show (2 : F) = 0 from by decide +kernel]

theorem turn_root : a.turn b (a.root b) = a.root b := by
  simp [root,turn,polar_diag,plane]

theorem turn_one : a.turn b 1 = 1 := by
  have hh := a.turn_mul b 1 1
  rw [one_mul] at hh
  exact mul_left_cancel (hh.symm.trans (mul_one _).symm)

theorem turn_twice (u : a.Kernel) :
    a.turn b (a.turn b u) * a.root b = a.root b * u := by
  change Kernel.product (a.turn b (a.turn b u)) (a.root b) = Kernel.product (a.root b) u
  have h0 (x) : a.plane x 0 = 0 := by simp [plane]
  have h1 (x) : a.plane 0 x = 0 := by simp [plane]
  have h2 (x) : a.level x 0 = 0 := by simp [level,bil]
  have h3 (x) : a.level 0 x = 0 := by simp [level,bil]
  apply Kernel.ext <;> simp only [Kernel.product,turn,root,polar,map_zero,plane_left,plane_right,
    h0,h1,h2,h3,zero_add,add_zero,add_assoc,twice] <;> abel_nf
  all_goals ring_nf; simp [show (2 : F) = 0 from by decide +kernel]

theorem turn_bijective : Function.Bijective (a.turn b) := by
  constructor
  · intro x y he
    apply mul_left_cancel (a := a.root b)
    rw [← a.turn_twice b x,← a.turn_twice b y,he]
  · intro y
    refine ⟨a.turn b ((a.root b)⁻¹ * y * a.root b),?_⟩
    refine mul_right_cancel (b := a.root b) ?_
    rw [turn_twice]
    simp [mul_assoc]

end Gruppen2048.Binary.Fourth.Flat.Point
