module
public import Gruppen2048.FlatVFixed

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {G : Type} [Group G]

theorem center_line : ∀ l c, ∀ k : K l,
    k*z = z*k → k*w = tau c (w : K l)*k → k = 1 ∨ k = v := by
  intro l c k h h'
  have he : ∀ l c, ∀ k : K l, k*z = z*k → k*w = tau c (w : K l)*k →
      k = 1 ∨ k = v := by decide +kernel
  exact he l c k h h'

theorem Index.nonzero (i : Index) : i.W ≠ 1 ∧ i.H ≠ 1 ∧ i.H ≠ i.W := by
  have hw : i.W ≠ 1 := fun h => (v_prop i.old).1 (i.step.inj (h.trans i.step.inc.map_one.symm))
  exact ⟨hw,fun h => (Ne.symm Bool.false_ne_true) (congrArg Step.M.flag h),
    fun h => (Ne.symm Bool.false_ne_true) (congrArg Step.M.flag h)⟩

theorem kernel_inj (j : i.N →* G) (hw : j i.W ≠ 1) (hh : j i.H ≠ 1)
    (hd : j i.H ≠ j i.W) : Function.Injective j := by
  let f := j.comp i.step.inc
  have hf : Function.Injective f := faithful f hw
  have ho : j i.H ∉ f.range := by
    rintro ⟨k,hk⟩
    have hu (x : K i.old) : k*x = tau i.rho x*k := by
      apply hf
      rw [map_mul,map_mul,hk]
      change j i.step.top * j (i.step.inc x) = j (i.step.inc (i.step.α x)) * j i.step.top
      rw [← map_mul,i.step.push,map_mul]
    have hz := hu z
    rw [(tau_terms _ _).2.2.1] at hz
    rcases center_line _ _ k hz (hu w) with rfl|rfl
    · exact hh (hk.symm.trans f.map_one)
    exact hd hk.symm
  apply (injective_iff_map_eq_one j).mpr
  rintro ⟨k,s⟩ he
  cases s
  · have hh : k = 1 := hf (he.trans f.map_one.symm)
    rw [hh];rfl
  rw [← i.step.form k true,if_pos rfl,map_mul] at he
  exact (ho ⟨k⁻¹,by rw [map_inv];exact inv_eq_of_mul_eq_one_right he⟩).elim

theorem Index.kernel_iff (j : i.N →* G) :
    Function.Injective j ↔ j i.W ≠ 1 ∧ j i.H ≠ 1 ∧ j i.H ≠ j i.W := by
  constructor
  · intro hj
    exact ⟨fun h => i.nonzero.1 (hj (h.trans j.map_one.symm)),
      fun h => i.nonzero.2.1 (hj (h.trans j.map_one.symm)),
      fun h => i.nonzero.2.2 (hj h)⟩
  rintro ⟨a,b,c⟩
  exact kernel_inj j a b c
end Gruppen2048.Flat.V
