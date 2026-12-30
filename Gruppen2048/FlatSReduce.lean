module
public import Gruppen2048.FlatSFixed

/-! Jeder Isomorphismus lässt sich in höchstens drei Erzeugerwechsel
und einen linearen Basiswechsel zerlegen. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open scoped commutatorElement
open Binary Chain PC
variable {d : ℕ}

set_option maxHeartbeats 8000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem w_case : ∀ i, ∀ k : K i, 1 ≤ dep k → dep (k^2) = 3 →
    ∀ x : K i, dep x = 2 → ⁅x,k⁆ = 1 → primeW k := by decide +kernel
theorem moveW : ∀ i, ∀ k : K i, primeW k → ∃ m, W i m = k ∧ Z i m = z ∧ Y m = 0 := by
  decide +kernel
theorem moveZ : ∀ i, ∀ k : K i, oddZ k = true → ∃ m, Z i m = k ∧ Y m = 0 := by
  decide +kernel
theorem moveY : ∀ t, C t = false → ∃ m, t = Y m := by decide +kernel

namespace Data
variable {a b : Data d}

theorem w_image (f : b.M ≃* a.M) : ∃ k : K a.i, f (b.j w) = a.j k ∧ primeW k := by
  obtain ⟨hr,hu,hw,hw2,_,hc,_⟩ := raw b.i
  obtain ⟨k,hk,hf⟩ := a.upper (by decide : 1 ≤ 1) (by decide)
    ((mem_iso f (b.j w) _).mpr ((b.mem (by decide) (by decide)).mpr hw.ge))
  obtain ⟨x,hx,hg⟩ := a.upper (by decide : 1 ≤ 2) (by decide)
    ((mem_iso f (b.j r) _).mpr ((b.mem (by decide) (by decide)).mpr hr.ge))
  have hs : a.j (k^2) = f (b.j u) := by rw [map_pow,hf,← map_pow,← map_pow,hw2]
  have hi : dep (k^2) = 3 := by
    have hh := (a.mem (by decide : 1 ≤ 3) (by decide) (k := k^2)).mp
    have hl := (a.no (by decide : 1 ≤ 4) (by decide) (k := k^2)).mp
    rw [hs,mem_iso,b.mem (by decide) (by decide)] at hh
    rw [hs,mem_iso,b.no (by decide) (by decide)] at hl
    omega
  have ht : dep x = 2 := by
    have hh := (a.no (by decide : 1 ≤ 3) (by decide) (k := x)).mp
    rw [hg,mem_iso,b.no (by decide) (by decide)] at hh
    change 2 ≤ dep x at hx
    omega
  refine ⟨k,hf.symm,w_case _ _ hk hi _ ht ?_⟩
  apply a.j_inj
  rw [map_commutatorElement,hg,hf,← map_commutatorElement,← map_commutatorElement,hc,map_one,map_one,map_one]

theorem z_image (f : b.M ≃* a.M) :
    oddZ (f (b.j z)).a = true ∧ C (a.t (f (b.j z)).v) = false := by
  have hz : oddZ (b.j z).a = true := (pair_ok b.i 0).2.1
  obtain ⟨h,hc⟩ := flag_transport f (b.j z)
  refine ⟨h.trans hz,(hc hz).trans ?_⟩
  change C (b.t 0) = false
  rw [b.ht.zero]
  decide

theorem reduceW (f : b.M ≃* a.M) (hz : f (b.j z) = a.j z) :
    ∃ (m : Move) (c : Data d), a.Moves c m ∧ c.Linear b := by
  obtain ⟨k,hk,h⟩ := w_image f
  obtain ⟨m,hw,hz',hy⟩ := moveW _ k h
  obtain ⟨c,hc,g,hg,he⟩ := a.perform m 0 (a.ht.zero.trans hy.symm)
  rw [hw] at hg
  have he' : g (c.j z) = a.j z := by rw [he,newZ,hz']; rfl
  refine ⟨m,c,hc,fixed (f.trans g.symm) ?_ ?_⟩
  · rw [MulEquiv.trans_apply,hk,← hg,g.symm_apply_apply]
  rw [MulEquiv.trans_apply,hz,← he',g.symm_apply_apply]

theorem reduceZ (f : b.M ≃* a.M) (hz : (f (b.j z)).v = 0) :
    ∃ (m : Move) (c : Data d), a.Moves c m ∧
      ∃ (n : Move) (e : Data d), c.Moves e n ∧ e.Linear b := by
  obtain ⟨m,h,h'⟩ := moveZ a.i _ (z_image f).1
  obtain ⟨c,hc,g,_,he⟩ := a.perform m 0 (a.ht.zero.trans h'.symm)
  have he' : g (c.j z) = f (b.j z) := by
    rw [he]
    exact Factor.Model.ext h hz.symm
  refine ⟨m,c,hc,reduceW (f.trans g.symm) ?_⟩
  rw [MulEquiv.trans_apply,← he',g.symm_apply_apply]

theorem reduce (f : b.M ≃* a.M) :
    ∃ (l : Move) (u : Data d), a.Moves u l ∧
    ∃ (m : Move) (c : Data d), u.Moves c m ∧
    ∃ (n : Move) (e : Data d), c.Moves e n ∧ e.Linear b := by
  obtain ⟨hz,hc⟩ := z_image f
  obtain ⟨l,h⟩ := moveY _ hc
  obtain ⟨u,hu,g,_,he⟩ := a.perform l _ h
  refine ⟨l,u,hu,reduceZ (f.trans g.symm) ?_⟩
  have hh : g (g.symm (f (b.j z)) * u.j z) ∈ series a.M 1 := by
    rw [map_mul,g.apply_symm_apply,he,a.series_eq (by decide) (by decide),a.D_one,
      Factor.Model.mul_v,a.odd_prod,hz]
    simp only [newZ,(pair_ok a.i l).2.1,Third.twice]
    exact ⟨trivial,rfl⟩
  rw [mem_iso,u.series_eq (by decide) (by decide),u.D_one,Factor.Model.mul_v] at hh
  exact (add_zero _).symm.trans hh.1

theorem move_iso (m : Move) (h : a.Moves b m) : Nonempty (b.M ≃* a.M) := by
  obtain ⟨hi,ht,⟨y,hy⟩,hq⟩ := h
  obtain ⟨c,⟨hi',ht',_,hq'⟩,f,_⟩ := a.perform m y hy
  have hL : c.Linear b :=
    ⟨hi.trans hi'.symm,LinearEquiv.refl _ _,fun x => congrFun (ht.trans ht'.symm) x,
      fun x => (hq x).trans (hq' x).symm⟩
  obtain ⟨g⟩ := linear_iso hL
  exact ⟨g.trans f⟩

end Data
end Gruppen2048.Flat.S
