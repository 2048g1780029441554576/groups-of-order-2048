module
public import Gruppen2048.FlatVLayers
public import Gruppen2048.FlatVFilter

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle

namespace Index
variable {i : Index} {n : ℕ}

theorem tau_dep : ∀ l c, ∀ k : K l,
    min 6 (dep k + 1) ≤ dep (tau c k * k⁻¹) ∧ 2 ≤ dep (tau c k * k⁻¹) := by
  decide +kernel

theorem h_br (k : K i.old) : ⁅i.H,i.step.inc k⁆ = i.step.inc (tau i.rho k * k⁻¹) :=
  (show Stamp i.step.inc i.H i.step from ⟨i.step.square,i.step.push⟩).bracket k

theorem floor_le (hn : 1 ≤ n) (hl : n < 6) : i.floor (n+1) ≤ i.floor n := by
  rintro _ ⟨x,hx,rfl⟩
  have hh := (memH hl).mp hx
  exact (floor_mem (by omega)).mpr (by omega)

theorem base_conj (hn : 1 ≤ n) {x : i.N} (hx : x ∈ i.floor n) (y : K i.old) :
    i.step.inc y * x * (i.step.inc y)⁻¹ ∈ i.floor n := by
  obtain ⟨k,hk,rfl⟩ := hx
  exact ⟨_,(H_normal hn).conj_mem _ hk y,by rw [map_mul,map_mul,map_inv]⟩

theorem floor_br (hn : 1 ≤ n) (hl : n < 6) (x : i.N) (hx : x ∈ i.floor n) (y : i.N) :
    ⁅x,y⁆ ∈ i.floor (n+1) := by
  obtain ⟨k,hk,rfl⟩ := hx
  obtain ⟨a,s⟩ := y
  have hb : ⁅i.step.inc k,i.step.inc a⁆ ∈ i.floor (n+1) :=
    ⟨_,H_br hn hl hk a,map_commutatorElement _ _ _⟩
  cases s
  · exact hb
  have ht : ⁅i.step.inc k,i.H⁆ ∈ i.floor (n+1) := by
    rw [← commutatorElement_inv,h_br]
    apply inv_mem
    have hh := (memH hl.le).mp hk
    exact (floor_mem hl).mpr (le_trans (by omega : n+1 ≤ min 6 (dep k + 1)) (tau_dep _ _ k).1)
  rw [← i.step.form a true,if_pos rfl,commutatorElement_mul_right_eq_mul_conj]
  simpa only [H,mul_assoc] using mul_mem hb (base_conj (by omega) ht a)

theorem h_all (y : i.N) : ⁅i.H,y⁆ ∈ i.floor 2 := by
  obtain ⟨a,s⟩ := y
  have he : ⁅i.H,i.step.inc a⁆ ∈ i.floor 2 := by
    rw [h_br];exact (floor_mem (by decide)).mpr (tau_dep _ _ _).2
  cases s
  · exact he
  rw [← i.step.form a true,if_pos rfl,commutatorElement_mul_right_eq_mul_conj]
  simpa [H,commutatorElement_self] using he

theorem phi_br (x : i.N) (hx : x ∈ i.phi) (y : i.N) : ⁅x,y⁆ ∈ i.floor 2 := by
  obtain ⟨k,s⟩ := x
  have h := floor_br (by decide : 1 ≤ 1) (by decide) (i.step.inc k)
    ((floor_mem (by decide)).mpr (phi_mem.mp hx)) y
  cases s
  · exact h
  rw [← i.step.form k true,if_pos rfl,commutatorElement_mul_left_eq_conj_mul]
  simpa only [H,mul_assoc] using mul_mem (base_conj (by decide) (h_all y) k) h

theorem floor_sq (hn : 1 ≤ n) (hl : n ≤ 6) (x : i.N) (hx : x ∈ i.floor n) :
    x^2 ∈ i.floor (min 6 (n+2)) := by
  obtain ⟨k,hk,rfl⟩ := hx
  have hh := (memH hl).mp hk
  rw [← map_pow]
  exact (floor_mem (min_le_left _ _)).mpr (le_trans
    (by omega : min 6 (n+2) ≤ min 6 (dep k+2)) (dep_sq _ k (by omega)))

theorem phi_sq (x : i.N) (hx : x ∈ i.phi) : x^2 ∈ i.floor 2 := by
  obtain ⟨a,s⟩ := x
  have h := floor_le (i:=i) (by decide : 1 ≤ 2) (by decide) (floor_sq
    (by decide : 1 ≤ 1) (by decide) (i.step.inc a) ((floor_mem (by decide)).mpr (phi_mem.mp hx)))
  cases s
  · exact h
  have hs : i.H^2 ∈ i.floor 2 := by
    rw [H,sq,i.step.square]
    apply (floor_mem (by decide)).mpr
    change 2 ≤ dep (if i.eps then (v : K i.old) else 1)
    have ht : ∀ l, 2 ≤ dep (v : K l) := by decide +kernel
    split;exact ht _;rw [d1];decide
  rw [← i.step.form a true,if_pos rfl,mul_sq_eq]
  have hc := base_conj (by decide : 1 ≤ 2) (h_all (i.step.inc a)) a⁻¹
  rw [map_inv,inv_inv] at hc
  exact mul_mem (mul_mem h hc) hs

theorem floor_phi : i.floor 2 ≤ i.phi := by
  rintro _ ⟨k,hk,rfl⟩
  have hh := (memH (by decide : 2 ≤ 6)).mp hk
  exact phi_mem.mpr (show 1 ≤ dep k from by omega)

end Index
end Gruppen2048.Flat.V
