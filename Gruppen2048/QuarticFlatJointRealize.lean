module

public import Gruppen2048.QuarticFlatJointBundle

/-! Realization and uniqueness of the stratum of a bundle of rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

theorem Bundle.realize (b : Bundle d r k) (hr : 0 < r) (he : e = r + k) :
    ∃ (a : Base d e) (p : Data a) (U : Coordinates e r k), Presents p b U := by
  obtain ⟨a,U,hc,hu⟩ := frame_exists he b.C b.nz b.X b.Q b.free
  obtain ⟨q,hq⟩ := split_exists b U
  have hk := radical_iff hq b.regular
  have hn : Base.Many.polar q ≠ 0 := by
    intro hz
    let i : Fin r := ⟨0,hr⟩
    obtain ⟨w,hw⟩ := U.surjective (unit i,0)
    have hh := (hk w).mp (by rw [hz,LinearMap.zero_apply])
    rw [hw] at hh
    exact one_ne_zero (show (1 : F) = 0 by simpa [unit] using congrFun hh i)
  have ha (x) (hx : a.C x = 0) : Base.Many.polar q (quad a.S x) = 0 := by
    rw [hk,hu]
    exact b.zero_axis (hc ▸ hx)
  let f := (LinearMap.fst F (Covec d) F).comp
    (b.M.comp ((LinearMap.snd F (Vec r) (Vec k)).comp U.toLinearMap))
  let n := (f.comp (rad q)).flip.comp (retract a)
  have hN (v w) : n v w = (b.M (U (rad q w)).2).1 (retract a v) := rfl
  have hm (v) (hv : a.C v = 0) (w) (hw : Base.Many.polar q w = 0) :
      n v w = (b.M (U w).2).1 v := by rw [hN,retract_id a hv,rad_id _ hw]
  have hp (v w) : n (retract a v) (rad q w) = n v w := by
    rw [hN,hN,retract_id a (retract_mem _ _),rad_id _ (rad_mem _ _)]
  have hl : Fits a (bit q) n := by
    apply (law_fits (t := expand (markArray b.M b.Q)) a _ _ ?_ ?_).mp
    · rw [hc]; exact b.law
    · intro x y hx hy
      rw [mark_eval,hm y hy _ (ha x hx),hu]
    intro x hx
    rw [mark_eval,bit_rad _ (ha x hx),hq,hu]
    simp only [b.zero_axis (hc ▸ hx),Base.Many.diag_zero,zero_add]
  exact ⟨a,⟨q,n,hn,ha,hp,hl⟩,U,hc,hu,hq,hm⟩

theorem Presents.same {a' : Base d e} {p' : Data a'} {V : Coordinates e r k}
    (h : Presents p b U) (h' : Presents p' b V) : p.key = p'.key := by
  let B := U.trans V.symm
  have hv (w) : V (B w) = U w := V.apply_symm_apply _
  refine Base.Many.key_eq.mpr ⟨B,fun _ => ?_,fun x => ?_,fun w => ?_,fun x hx w hw => ?_⟩
  · exact congrArg (fun l : Covec d => l _) (h'.char.trans h.char.symm)
  · change B (quad a.S x) = quad a'.S x
    apply V.injective
    rw [hv,h.rows,h'.rows]
  · rw [h'.square,h.square,hv]
  change p'.n x (B w) = _
  have hx' : a'.C x = 0 := by rw [h'.char,← h.char,hx]
  have hw' : Base.Many.polar p'.q (B w) = 0 := by rw [h'.kernel,hv,← h.kernel,hw]
  rw [h'.mark _ hx' _ hw',hv,h.mark _ hx _ hw]

noncomputable def Bundle.key (b : Bundle d r k) (hr : 0 < r) (he : e = r + k) :
    Code.Strata d e := (b.realize hr he).choose_spec.choose.key

theorem Presents.key (h : Presents p b U) (hr : 0 < r) (he : e = r + k) :
    b.key hr he = p.key := (b.realize hr he).choose_spec.choose_spec.choose_spec.same h

end Gruppen2048.Binary.Fourth.Flat.Joint
