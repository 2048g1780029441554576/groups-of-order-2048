module
public import Gruppen2048.FlatVSmallNeat

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index}

theorem Step.minimal (s : Step i.N) (hm : Mild s) (hn : Index.neat (s.α i.Z).low)
    (hv : validFace i (view s.α)) : Least s.α := by
  refine ⟨hn,fun k hk he => ?_⟩
  have ht : shifted s.α k i.Z = s.α i.Z := by
    apply neat_stable he hn
    rw [shift_apply,← commutatorElement_def]
    exact Index.phi_br _ hk _
  obtain ⟨l,rfl⟩ := s.onto k
  have hl : l ∈ i.phi := (hm.odd l).symm.trans hk
  have hz : l*i.Z = i.Z*l := by
    apply s.inject
    rw [map_mul,map_mul]
    exact mul_inv_eq_iff_eq_mul.mp ht
  obtain ⟨a,b,c,hl'⟩ := commute_z hl hz
  obtain ⟨_,hh,hz,hu,_⟩ := hv
  let d := (if b then i.Z*i.Z else 1)*(if c then i.H else 1)
  have heq : shifted s.α (s.α l) = shifted s.α (s.α d) := by
    ext x
    rw [shift_apply,shift_apply,← map_mul,← map_inv,← map_mul,← map_mul,← map_inv,← map_mul]
    have h' : l = (if a then i.W else 1)*d := by rw [hl',mul_assoc]
    rw [h']
    cases a
    · simp
    simp only [↓reduceIte,mul_inv_rev]
    rw [centralW d,mul_assoc d i.W x,centralW x,← mul_assoc d x i.W,mul_assoc (d*x) i.W,← mul_assoc i.W d⁻¹,centralW d⁻¹];group
  rw [heq] at he ⊢
  have hd : s.α d ∈ i.phi := by
    rw [show (s.α d ∈ i.phi) = (Index.odd (s.α d) = false) from rfl,hm.odd]
    have h₁ : i.H ∈ i.phi := o1 _
    have h₂ : i.Z*i.Z ∈ i.phi := by
      change Index.odd _ = false;rw [Index.odd_mulN,Bool.xor_self]
    exact show d ∈ i.phi from mul_mem (by split;exact h₂;exact one_mem _)
      (by split;exact h₁;exact one_mem _)
  have hs : testShift (view s.α) (s.α d) := by
    unfold d
    cases b <;> cases c <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,mul_one,map_mul,map_one]
    · intro _ _;simp [after]
    · exact hh
    · exact hz
    exact hu
  exact hs hd he
end Gruppen2048.Flat.V
