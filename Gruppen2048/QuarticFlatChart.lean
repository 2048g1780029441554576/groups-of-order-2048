module

public import Gruppen2048.QuarticFlatExtend
public import Gruppen2048.CubicMotion

/-! Coordinates above the class-two quotient. Only the two bottom axes are split at this stage. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

structure Chart (d : ℕ) (G : Type) [Group G] where
  S : Family d 2
  C : Covec d
  P : Vec d →ₗ[F] Vec 2
  nz : C ≠ 0
  surj : Function.Surjective P
  diag : ∀ v, quad S v = C v • P v
  X : G → Vec d
  Y : G → Vec 2
  onto : ∀ v w, ∃ u, X u = v ∧ Y u = w
  xm : ∀ u v, X (u*v) = X u + X v
  ym : ∀ u v, Y (u*v) = Y u + Y v + cross S (X u) (X v)
  Z : F → F → G
  zx : ∀ z t, X (Z z t) = 0
  zy : ∀ z t, Y (Z z t) = 0
  cover : ∀ u, X u = 0 → Y u = 0 → ∃ z t, u = Z z t
  inj : ∀ {z t j k}, Z z t = Z j k → z = j ∧ t = k
  add : ∀ z t j k, Z z t * Z j k = Z (z+j) (t+k)
  shift : ∀ u z t, u * Z z t = Z z (t + C (X u) * z) * u
  mixed : ∀ u v, X v = 0 → ∃ t, u*v = Z (det (P (X u)) (Y v)) t * (v*u)
  middle : ∀ u v, X u = 0 → X v = 0 → u*v = Z 0 (det (Y u) (Y v)) * (v*u)

theorem det_add (x y z : Vec 2) : det (x+y) z = det x z + det y z := by
  simp only [det,Pi.add_apply,add_mul]; abel

theorem det_add' (x y z : Vec 2) : det x (y+z) = det x y + det x z := by
  simp only [det,Pi.add_apply,mul_add]; abel

theorem det_swap (x y : Vec 2) : det x y = det y x := by unfold det; ring

theorem det_diag (x : Vec 2) : det x x = 0 := (det_zero _ _).mpr (Or.inr (Or.inr rfl))

namespace Chart

variable {d : ℕ} {G : Type} [Group G] (a : Chart d G)

theorem identity : a.Z 0 0 = 1 :=
  mul_right_cancel (b := a.Z 0 0) (by rw [a.add,zero_add,one_mul])

theorem x1 : a.X 1 = 0 := by rw [← a.identity,a.zx]

theorem y1 : a.Y 1 = 0 := by rw [← a.identity,a.zy]

theorem add_right (z t j k) (u : G) :
    a.Z z t * (a.Z j k * u) = a.Z (z+j) (t+k) * u := by rw [← mul_assoc,a.add]

theorem pass {u : G} (hu : a.C (a.X u) = 0) (z t) : u * a.Z z t = a.Z z t * u := by
  rw [a.shift,hu,zero_mul,add_zero]

theorem pass_right {u : G} (hu : a.C (a.X u) = 0) (z t) (v : G) :
    u * (a.Z z t * v) = a.Z z t * (u*v) := by rw [← mul_assoc,a.pass hu,mul_assoc]

theorem left {u : G} (hu : a.X u = 0) (v : G) : a.Y (u*v) = a.Y u + a.Y v := by
  simp [a.ym,hu,cross]

theorem fibres {u v : G} (hx : a.X u = a.X v) (hy : a.Y u = a.Y v) :
    ∃ z t, u = a.Z z t * v := by
  have he : a.X (u*v⁻¹) = 0 := by rw [a.xm,hx,← a.xm,mul_inv_cancel,a.x1]
  have hw : a.Y (u*v⁻¹) = 0 := by rw [a.ym,hx,hy,← a.ym,mul_inv_cancel,a.y1]
  obtain ⟨z,t,h⟩ := a.cover _ he hw
  exact ⟨z,t,mul_inv_eq_iff_eq_mul.mp h⟩

theorem rotate {s : G} (hs : a.C (a.X s) = 1) (z t) :
    MulAut.conj s (a.Z z t) = a.Z z (t+z) := by
  rw [MulAut.conj_apply,a.shift,hs,one_mul,mul_inv_cancel_right]

theorem cross_swap {s u : G} (hs : a.C (a.X s) = 1) (hu : a.C (a.X u) = 0) :
    a.Y (s*u) = a.P (a.X u) + a.Y (u*s) := by
  have hh := motion_quad_add a.S (a.X s) (a.X u)
  rw [a.diag,a.diag,a.diag,map_add,map_add,hs,hu,add_zero,one_smul,one_smul,
    zero_smul,add_zero] at hh
  have hh' := add_left_cancel hh
  rw [a.ym,a.ym,hh']
  rw [add_add_add_comm _ _ (a.Y u + _) _,twice,add_zero]
  abel

end Gruppen2048.Binary.Fourth.Flat.Chart
