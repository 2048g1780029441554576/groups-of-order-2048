module
public import Gruppen2048.FlatVLayers

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
namespace Index
variable {i : Index} {l : I}

def trim (c : Bool) (a x : K l) (d : ℕ) :=
  if x.x.val.testBit d then a*x*(tau c a)⁻¹ else x

def cleared (c : Bool) (x : K l) :=
  trim c (r^2) (trim c u (trim c r (trim c w x 3) 1) 4) 2

def neat (x : K l) := x.x.val % 32 ≤ 1

instance (x : K l) : Decidable (neat x) := by unfold neat;infer_instance

set_option maxHeartbeats 32000000 in
theorem cleared_neat : ∀ l c, ∀ x : K l, oddZ x = true → neat (cleared c x) := by
  decide +kernel

theorem turn_value (s : Bool) (a : K i.old) : i.step.turn s a = tau (s && i.rho) a := by
  cases s <;> simp [Step.turn,step,alpha,tau]

theorem trim_one (x : K i.old) (s : Bool) (a : K i.old) (ha : oddZ a = false) (d : ℕ) :
    ∃ k ∈ i.phi, k * (⟨x,s⟩ : i.N) * k⁻¹ = ⟨trim (s && i.rho) a x d,s⟩ := by
  unfold trim
  split
  · refine ⟨i.step.inc a,ha,?_⟩
    rw [← map_inv]
    change Step.M.mk ((a*x*1) * i.step.turn (false ^^ s) a⁻¹ *
        i.step.carry (false ^^ s) false) ((false ^^ s) ^^ false) = _
    have ht : i.step.turn s a⁻¹ = (i.step.turn s a)⁻¹ := by
      unfold Step.turn;split;exact map_inv _ _;rfl
    simp only [Bool.false_xor,Bool.xor_false,ht,turn_value,Step.carry,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,mul_one]
  exact ⟨1,one_mem _,by simp⟩

theorem clean (x : i.N) (hx : odd x = true) :
    ∃ k ∈ i.phi, neat (k*x*k⁻¹).low := by
  obtain ⟨x,s⟩ := x
  have hn : ∀ l, oddZ (w : K l) = false ∧ oddZ (r : K l) = false ∧
      oddZ (u : K l) = false ∧ oddZ ((r : K l)^2) = false := by decide +kernel
  obtain ⟨hb,hr,hu,hv⟩ := hn i.old
  obtain ⟨a,ha,ea⟩ := trim_one (i:=i) x s _ hb 3
  obtain ⟨b,hb,eb⟩ := trim_one (i:=i) (trim (s && i.rho) w x 3) s _ hr 1
  obtain ⟨c,hc,ec⟩ := trim_one (i:=i) (trim (s && i.rho) r
    (trim (s && i.rho) w x 3) 1) s _ hu 4
  obtain ⟨d,hd,ed⟩ := trim_one (i:=i) (trim (s && i.rho) u (trim (s && i.rho) r
    (trim (s && i.rho) w x 3) 1) 4) s _ hv 2
  refine ⟨d*(c*(b*a)),mul_mem hd (mul_mem hc (mul_mem hb ha)),?_⟩
  have aux (a b x : i.N) : a*b*x*(a*b)⁻¹ = a*(b*x*b⁻¹)*a⁻¹ := by group
  rw [aux,aux,aux,ea,eb,ec,ed]
  exact cleared_neat i.old _ x hx

end Index
end Gruppen2048.Flat.V
