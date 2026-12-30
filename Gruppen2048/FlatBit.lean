module

public import Gruppen2048.FlatTail
public import Gruppen2048.Forms

/-! Rechnungen in Schichten der Ordnung zwei. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain

variable {G : Type} [Group G] {i j : ℕ} {x y : G}

noncomputable def bit (i : ℕ) (x : G) : F := by
  classical
  exact if x ∈ series G (i+1) then 0 else 1

theorem bit_zero : bit i x = 0 ↔ x ∈ series G (i+1) := by
  classical
  simp [bit]

theorem bit_one : bit i x = 1 ↔ x ∉ series G (i+1) := by
  classical
  simp [bit]

@[simp] theorem bit_identity : bit i (1 : G) = 0 := bit_zero.mpr (one_mem _)

@[simp] theorem bit_inv (x : G) : bit i x⁻¹ = bit i x := by
  classical
  simp [bit]

@[simp] theorem bit_conj (x y : G) : bit i (x*y*x⁻¹) = bit i y := by
  classical
  have hh : x*y*x⁻¹ ∈ series G (i+1) ↔ y ∈ series G (i+1) := by
    have hn : (series G (i+1)).Normal := inferInstance
    exact ⟨fun h => by simpa [mul_assoc] using hn.conj_mem _ h x⁻¹,fun h => hn.conj_mem _ h x⟩
  simp only [bit,hh]

theorem bit_swap (i : ℕ) (x y : G) : bit i ⁅x,y⁆ = bit i ⁅y,x⁆ := by
  rw [← commutatorElement_inv,bit_inv]

theorem twice (x : F) : x+x = 0 := by
  rw [← two_mul,show (2 : F) = 0 by decide +kernel,zero_mul]

variable [Finite G]

omit [Finite G] in
theorem bit_eq {j : ℕ} (h : x ∈ series G (i+1) ↔ y ∈ series G (j+1)) : bit i x = bit j y := by
  by_cases hx : x ∈ series G (i+1)
  · rw [bit_zero.mpr hx,bit_zero.mpr (h.mp hx)]
  rw [bit_one.mpr hx,bit_one.mpr (mt h.mpr hx)]

theorem Line.mul (l : Line G i) (hx : x ∈ series G i) (hy : y ∈ series G i) :
    bit i (x*y) = bit i x + bit i y := by
  by_cases h : x ∈ series G (i+1)
  · rw [bit_zero.mpr h,zero_add]
    have hh : x*y ∈ series G (i+1) ↔ y ∈ series G (i+1) := (series G (i+1)).mul_mem_cancel_left h
    exact bit_eq hh
  by_cases k : y ∈ series G (i+1)
  · rw [bit_zero.mpr k,add_zero]
    have hh : x*y ∈ series G (i+1) ↔ x ∈ series G (i+1) := (series G (i+1)).mul_mem_cancel_right k
    exact bit_eq hh
  rw [bit_zero.mpr (mul_mem_of_index l.index hx hy h k),bit_one.mpr h,bit_one.mpr k,twice]

theorem Line.left (l : Line G j) (g : G) (hx : ⁅x,g⁆ ∈ series G j) (hy : ⁅y,g⁆ ∈ series G j) :
    bit j ⁅x*y,g⁆ = bit j ⁅x,g⁆ + bit j ⁅y,g⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    l.mul ((inferInstance : (series G j).Normal).conj_mem _ hy x) hx,bit_conj,add_comm]

theorem Line.right (l : Line G j) (g : G) (hx : ⁅g,x⁆ ∈ series G j) (hy : ⁅g,y⁆ ∈ series G j) :
    bit j ⁅g,x*y⁆ = bit j ⁅g,x⁆ + bit j ⁅g,y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj,
    show ⁅g,x⁆ * x * ⁅g,y⁆ * x⁻¹ = ⁅g,x⁆ * (x * ⁅g,y⁆ * x⁻¹) by simp [mul_assoc],
    l.mul hx ((inferInstance : (series G j).Normal).conj_mem _ hy x),bit_conj]

theorem Line.scale (l : Line G i) (f : G → F)
    (hm : ∀ u ∈ series G i, ∀ v ∈ series G i, f (u*v) = f u + f v)
    (hz : ∀ u ∈ series G (i+1), f u = 0)
    (hx : x ∈ series G i) (hn : x ∉ series G (i+1)) (hy : y ∈ series G i) :
    f y = bit i y * f x := by
  by_cases h : y ∈ series G (i+1)
  · rw [hz y h,bit_zero.mpr h,zero_mul]
  have he := hz _ (mul_mem_of_index l.index hx hy hn h)
  rw [hm _ hx _ hy] at he
  rw [bit_one.mpr h,one_mul]
  exact add_left_cancel (he.trans (twice (f x)).symm)

theorem Line.br (l : Line G i) (l' : Line G (i+1))
    (hx : x ∈ series G i) (hn : x ∉ series G (i+1)) (hy : y ∈ series G i) (g : G) :
    bit (i+1) ⁅y,g⁆ = bit i y * bit (i+1) ⁅x,g⁆ :=
  l.scale (fun u => bit (i+1) ⁅u,g⁆)
    (fun _ hu _ hv => l'.left g (br_mem hu g) (br_mem hv g))
    (fun _ hu => bit_zero.mpr (br_mem hu g)) hx hn hy

theorem Line.right_sq (l : Line G (i+1)) (s : Skip G i) (h : ⁅x,y⁆ ∈ series G i) :
    bit (i+1) ⁅x,y^2⁆ = bit (i+1) ⁅⁅x,y⁆,y⁆ := by
  have he : ⁅x,y^2⁆ = ⁅⁅x,y⁆,y⁆ * (y * ⁅x,y⁆^2 * y⁻¹) := by
    simp [commutatorElement_def, sq, mul_assoc]
  rw [he,l.mul (br_mem h y) ((inferInstance : (series G (i+1)).Normal).conj_mem _ (sq_mem h) y),
    bit_conj,bit_zero.mpr (s _ h),add_zero]

end Gruppen2048.Flat
