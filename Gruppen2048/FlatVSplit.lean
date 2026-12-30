module
public import Gruppen2048.FlatVSpine
public import Gruppen2048.FlatVDeep

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {G : Type} [Group G] [Finite G] {i : I} {p : Frame G 6}

theorem z_comm : ∀ i, ∀ k : K i, k*z = z*k →
    ∃ a b c : Fin 2, k = v^a.val * (z^2)^b.val * z^c.val := by decide +kernel

namespace Spine
variable (s : Spine p i)

@[simp] theorem jv : s.j v = p.w^4 := by rw [← last_bit,map_pow,s.jw]
@[simp] theorem jr : s.j r = p.r := by rw [r_eq,map_commutatorElement,s.jw,s.jz];rfl

theorem mem (k : K i) : s.j k ∈ p.core := by
  induction k using ind with
  | h => rw [map_one]; exact one_mem _
  | step t ih a =>
    rw [map_mul]
    apply mul_mem ih
    unfold gen
    split
    · rw [s.jw]; exact p.core_le p.hw
    split
    · rw [s.jr]; exact p.core_le (series_antitone (by decide : 1 ≤ 2) p.hr)
    rw [s.jz]
    exact p.z_mem

theorem outside (d : Rad p) : d.h ∉ s.j.range := by
  rintro ⟨k,hk⟩
  have he : k*z = z*k := s.inj (by rw [map_mul,map_mul,s.jz,hk,d.hz.eq])
  obtain ⟨a,b,c,rfl⟩ := z_comm _ _ he
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,s.jv,s.jz] at hk
  have hv := pow_mem (series_antitone (by decide : 2 ≤ 5) (w4 p).1) a.val
  have hv' := series_antitone (by decide : 1 ≤ 2) hv
  have hb := pow_mem (Binary.sq_mem p.z) b.val
  have hc := (Subgroup.mul_mem_cancel_left _ (mul_mem hv' hb)).mp (hk.symm ▸ d.mem :
    (p.w^4)^a.val * (p.z^2)^b.val * p.z^c.val ∈ series G 1)
  have he : p.z^c.val = 1 := by
    fin_cases c
    · exact pow_zero _
    exact (p.outside (by simpa using hc)).elim
  rw [he,mul_one] at hk
  have ha := p.toAxes.a_mul hv' hb
  rw [hk,d.a,p.toAxes.a_zero hv,zero_add] at ha
  fin_cases b
  · apply d.non
    rw [← hk]
    simpa using hv
  have h : (0 : F) = 1 := by simpa [p.toAxes.a_z] using ha
  exact zero_ne_one h

end Spine

end Gruppen2048.Flat.V
