module
public import Gruppen2048.FlatVSeed

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index}

def shortZ (l : I) (a : Fin 8) : K l := elt (a.val%2 + a.val/2*32)

theorem shortZ_cover : ∀ l, ∀ k : K l, Index.neat k → ∃ a : Fin 8, k = shortZ l a := by
  decide +kernel

theorem shortZ_sep : ∀ l, ∀ a b, 2 ≤ dep (shortZ l a * (shortZ l b)⁻¹) →
    shortZ l a = shortZ l b := by decide +kernel

theorem neat_stable {x y : i.N} (hx : Index.neat x.low) (hy : Index.neat y.low)
    (ht : x*y⁻¹ ∈ i.floor 2) : x = y := by
  obtain ⟨k,hk,h⟩ := ht
  have he := (eq_mul_inv_iff_mul_eq.mp h).symm
  have hf : x.low = k*y.low := by
    rw [he]
    change k*y.low*1 = _
    rw [mul_one]
  have hi : x.low*y.low⁻¹ = k := by rw [hf,mul_inv_cancel_right]
  obtain ⟨a,ha⟩ := shortZ_cover _ _ hx
  obtain ⟨b,hb⟩ := shortZ_cover _ _ hy
  rw [ha,hb] at hi
  have hj : 2 ≤ dep k := hk
  have h' := shortZ_sep i.old a b (by rw [hi];exact hj)
  rw [h',mul_inv_cancel] at hi
  rw [he,← hi,map_one,one_mul]

theorem commute_z {k : i.N} (hk : k ∈ i.phi) (he : k*i.Z = i.Z*k) :
    ∃ a b c : Bool, k = (if a then i.W else 1) * (if b then i.Z*i.Z else 1) *
      (if c then i.H else 1) := by
  have hz : k.low*z = z*k.low := by
    have hh := congrArg Step.M.low he
    change k.low*i.step.turn k.flag z*i.step.carry k.flag false = z*k.low*1 at hh
    rw [Index.turn_value,(tau_terms _ _).2.2.1] at hh
    simpa [Step.carry] using hh
  have hu : ∀ l, ∀ x : K l, oddZ x = false → x*z = z*x → ∃ a b : Bool,
      x = (if a then v else 1)*(if b then z*z else 1) := by decide +kernel
  obtain ⟨a,b,ha⟩ := hu _ k.low hk hz
  refine ⟨a,b,k.flag,?_⟩
  have hf : i.step.inc k.low = (if a then i.W else 1)*(if b then i.Z*i.Z else 1) := by
    rw [ha,map_mul,apply_ite i.step.inc,apply_ite i.step.inc,map_one,map_mul];rfl
  rw [← hf]
  exact (i.step.form k.low k.flag).symm

theorem centralW (x : i.N) : i.W*x = x*i.W := by
  obtain ⟨k,s⟩ := x
  change Step.M.mk (v*k*1) (false ^^ s) =
    Step.M.mk (k*i.step.turn s v*i.step.carry s false) (s ^^ false)
  rw [Index.turn_value,(tau_terms _ _).2.1,(validCenter _ k).1]
  simp [Step.carry]

theorem Step.inject (s : Step i.N) : Function.Injective s.α := by
  intro x y he
  have h := s.cross x
  rw [he,s.cross] at h
  exact (mul_left_cancel h).symm

end Gruppen2048.Flat.V
