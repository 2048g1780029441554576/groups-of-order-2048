module
public import Gruppen2048.FlatLMove

/-! Jeder Isomorphismus lässt sich in höchstens drei Erzeugerwechsel
und einen linearen Basiswechsel zerlegen. -/
@[expose] public section
namespace Gruppen2048.Flat.L

open scoped commutatorElement
open Binary Chain PC
variable {d : ℕ}

namespace Data
variable {a b : Data d} [LayerFacts] [MoveFacts]

theorem w_image (f : b.M ≃* a.M) : ∃ k : K a.i, f (b.j w) = a.j k ∧ primeW k := by
  obtain ⟨hr,hu,hw,hw2,_⟩ := raw b.i
  obtain ⟨k,hk,hf⟩ := a.upper (by decide : 1 ≤ 1) (by decide)
    ((mem_iso f (b.j w) _).mpr ((b.mem (by decide) (by decide)).mpr hw.ge))
  have hs : a.j (k^2) = f (b.j u) := by rw [map_pow,hf,← map_pow,← map_pow,hw2]
  have hi : dep (k^2) = 3 := by
    have hh := (a.mem (by decide : 1 ≤ 3) (by decide) (k := k^2)).mp
    have hl := (a.no (by decide : 1 ≤ 4) (by decide) (k := k^2)).mp
    rw [hs,mem_iso,b.mem (by decide) (by decide)] at hh
    rw [hs,mem_iso,b.no (by decide) (by decide)] at hl
    omega
  exact ⟨k,hf.symm,w_case _ _ hk hi⟩

theorem cz : ∀ i, cval i 0 = false := by decide +kernel

theorem z_image (f : b.M ≃* a.M) :
    oddZ (f (b.j z)).a = true ∧ cval a.i (a.t (f (b.j z)).v) = false := by
  have hz : oddZ (b.j z).a = true := (raw b.i).2.2.2.2
  obtain ⟨h,hc⟩ := flag_transport f (b.j z)
  refine ⟨h.trans hz,(hc hz).trans ?_⟩
  change cval b.i (b.t 0) = false
  rw [b.ht.zero,cz]

theorem reduceW (f : b.M ≃* a.M) (hz : f (b.j z) = a.j z) :
    ∃ (m : Move) (c : Data d), a.Moves c m 0 ∧ c.Linear b := by
  obtain ⟨k,hk,h⟩ := w_image f
  obtain ⟨m,hw,hz',hy⟩ := moveW _ k h
  obtain ⟨c,hc,g,hg,he⟩ := a.perform m 0 (a.ht.zero.trans hy.symm) (by rw [hy,cz])
  rw [hw] at hg
  have he' : g (c.j z) = a.j z := by rw [he,newZ,hz']; rfl
  refine ⟨m,c,hc,fixed (f.trans g.symm) ?_ ?_⟩
  · rw [MulEquiv.trans_apply,hk,← hg,g.symm_apply_apply]
  rw [MulEquiv.trans_apply,hz,← he',g.symm_apply_apply]

theorem reduceZ (f : b.M ≃* a.M) (hz : (f (b.j z)).v = 0) :
    ∃ (m : Move) (c : Data d), a.Moves c m 0 ∧
      ∃ (n : Move) (e : Data d), c.Moves e n 0 ∧ e.Linear b := by
  obtain ⟨m,h,h'⟩ := moveZ a.i _ (z_image f).1
  obtain ⟨c,hc,g,_,he⟩ := a.perform m 0 (a.ht.zero.trans h'.symm) (by rw [h',cz])
  have he' : g (c.j z) = f (b.j z) := by
    rw [he]
    exact Factor.Model.ext h hz.symm
  refine ⟨m,c,hc,reduceW (f.trans g.symm) ?_⟩
  rw [MulEquiv.trans_apply,← he',g.symm_apply_apply]

theorem reduce (f : b.M ≃* a.M) :
    ∃ (l : Move) (u : Data d) (y : Vec d), a.Moves u l y ∧
    ∃ (m : Move) (c : Data d), u.Moves c m 0 ∧
    ∃ (n : Move) (e : Data d), c.Moves e n 0 ∧ e.Linear b := by
  obtain ⟨hz,hc⟩ := z_image f
  obtain ⟨l,h⟩ := moveY (a.t (f (b.j z)).v)
  obtain ⟨u,hu,g,_,he⟩ := a.perform l _ h (by rw [← h,hc])
  refine ⟨l,u,_,hu,reduceZ (f.trans g.symm) ?_⟩
  have hh : g (g.symm (f (b.j z)) * u.j z) ∈ series a.M 1 := by
    rw [map_mul,g.apply_symm_apply,he,a.series_eq (by decide) (by decide),a.D_one,
      Factor.Model.mul_v,a.odd_prod,hz]
    simp only [newZ,(pair_good a.i l).2,Third.twice]
    exact ⟨trivial,rfl⟩
  rw [mem_iso,u.series_eq (by decide) (by decide),u.D_one,Factor.Model.mul_v] at hh
  exact (add_zero _).symm.trans hh.1

theorem move_iso (m : Move) {y : Vec d} (h : a.Moves b m y) : Nonempty (b.M ≃* a.M) := by
  obtain ⟨hc,hi,ht,hy,hq⟩ := h
  obtain ⟨c,⟨_,hi',ht',_,hq'⟩,f,_⟩ := a.perform m y hy hc.2
  have hL : c.Linear b :=
    ⟨hi.trans hi'.symm,LinearEquiv.refl _ _,fun x => congrFun (ht.trans ht'.symm) x,
      fun x => (hq x).trans (hq' x).symm⟩
  obtain ⟨g⟩ := linear_iso hL
  exact ⟨g.trans f⟩

end Data
end Gruppen2048.Flat.L
