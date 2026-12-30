module
public import Gruppen2048.FlatVTag

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N}

def Marked (a : i.N →* i.N) := a (i.Z^2)*(i.Z^2)⁻¹ ∉ i.floor 3

theorem Valid.mark (h : Valid p) : Marked p.r.α ∨ Marked p.s.α ∨ Marked p.t.α := by
  obtain ⟨f,d,_,_,hz,_,_,_⟩ := h.scene
  obtain ⟨x,hx⟩ := f.toAxes.B_nonzero
  by_contra! hh
  have hb (a : p.M) (ha : a ∈ series p.M 1) : f.toAxes.B a = 0 :=
    bit_zero.mpr (br_first (Binary.sq_mem _) ha)
  have hc (k : i.N) : f.toAxes.B (p.inc k) = 0 := by
    by_cases hk : Index.odd k = false
    · exact hb _ (h.one.mpr hk)
    have ht : ∀ l, oddZ (z : K l) = true := by decide +kernel
    have hu : p.inc (k*i.Z) ∈ series p.M 1 := by
      apply h.one.mpr
      change Index.odd _ = false
      rw [Index.odd_mulN,Bool.eq_true_of_not_eq_false hk,
        show Index.odd i.Z = true from ht i.old];rfl
    have hv := hb _ hu
    rwa [map_mul,f.toAxes.B_mul,← hz,f.toAxes.B_z,add_zero] at hv
  have hs {s : Step i.N} {g : p.M} (a : Stamp p.inc g s) (b : ¬ Marked s.α) :
      ∀ e : Bool, f.toAxes.B (if e then g else 1) = 0 := by
    intro e
    cases e
    · exact hb _ (one_mem _)
    change bit 2 ⁅f.z^2,g⁆ = 0
    rw [bit_swap,hz,← map_pow,a.bracket,bit_zero,image_mem p.inj (h.level 3 (by decide) (by decide)).symm]
    exact not_not.mp b
  obtain ⟨k,l,m,n,rfl⟩ := p.all x
  rw [f.toAxes.B_mul,f.toAxes.B_mul,f.toAxes.B_mul,hc,hs p.own.one hh.1,
    hs p.own.two hh.2.1,hs p.own.three hh.2.2,add_zero,add_zero,add_zero] at hx
  exact zero_ne_one hx

theorem even_floor {a : i.N} (h : a.flag = false) (hd : 3 ≤ dep a.low) : a ∈ i.floor 3 := by
  obtain ⟨x,s⟩ := a
  change s = false at h
  subst s
  exact (Index.floor_mem (by decide : 3 ≤ 6)).mpr hd
end Gruppen2048.Flat.V
