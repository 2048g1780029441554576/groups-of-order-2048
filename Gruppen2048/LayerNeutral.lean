module

public import Gruppen2048.LayerLinearTop
public import Gruppen2048.LayerChain

/-! Die Identitätszeile bei symmetrischem Ursprung. Die Reihenfolge
der Variablen ist frei wählbar. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

attribute [local instance] restGroup

variable {d e k n s t : ℕ} {A : Datum d e k} {r : Next A k}

theorem neutral (o : Start r) (c : Eval.Code)
    {v : Vec n →ₗ[F] X d e k k} {w : Vec c.r →ₗ[F] Params d e k k}
    (b : BasisTest r v w s t)
    (hm : ∀ u v : Twist A.s, u*v = v*u) (hc : r.C = 0)
    (ht : ∀ u v, o.t u v = o.t v u)
    (hj : J A.s 1 r.T r.C = LinearMap.range (lines d k))
    (hd : c.m + d*k = Fintype.card (Pair d) * k)
    (order : Vec c.cols.length ≃ Vec n × Vec c.r)
    (he : ∀ x, Eval.Holds c x ↔ ∀ (i j : Fin d), i < j →
      pol (slopeAt (b.lowerAt (order x).1) (w (order x).2).1 (w (order x).2).2.2)
        (unit i) (unit j) = 0) : o.Explains 1 c := by
  let K := J A.s 1 r.T r.C
  have hd' : Module.finrank F ((Pair d → Vec k) ⧸ K) = Module.finrank F (Vec c.m) := by
    rw [Module.finrank_fin_fun,show K = _ from hj]
    exact Nat.add_right_cancel ((lines_dim (d:=d) (k:=k)).trans hd.symm)
  let f := Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd')
  let π := f.toLinearMap.comp K.mkQ
  have hk : LinearMap.ker π = K := by
    ext x
    rw [LinearMap.mem_ker]
    change f (K.mkQ x) = 0 ↔ _
    rw [map_eq_zero_iff f f.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have hK : K ≤ LinearMap.ker π := hk.ge
  let g := w.codRestrict (LinearMap.ker (shearMatrix r)) b.rest
  have hg : Function.Surjective g := b.rest_onto
  refine Explains.projected {
    n := n
    U := MulEquiv.refl _
    ht := OnTop.one _
    v := b.lowerAt
    b := fun _ => 0
    π := π
    R := fun i => (o.restMap (b.lowerAt i) π hK).comp g
    order := order
    separated := (b.cells o).1
    complete := ?_
    shift := fun i => one_smul _ _
    onto := f.surjective.comp K.mkQ_surjective
    kernel := ?_
    image := ?_
    equations := ?_ }
  · intro z _
    obtain ⟨i,hi⟩ := (b.cells o).2 (o.projectCell z)
    exact ⟨i,(o.projectCell_eq _ _).mp hi.symm⟩
  · have hz : deltaTop (1 : First d) (MulEquiv.refl (V k)) = 0 := by
      refine LinearMap.ext fun l => ?_
      rw [deltaTop,LinearMap.sub_apply,top_one,LinearMap.id_apply,sub_self,LinearMap.zero_apply]
    change LinearMap.ker π = K ⊔ LinearMap.range (deltaTop (1 : First d) (MulEquiv.refl (V k)))
    rw [hk,hz,LinearMap.range_zero,sup_bot_eq]
  · intro i
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr hg,Submodule.map_top,o.rest_image]
  · intro x
    let u := g (order x).2
    obtain ⟨p,hp,hs⟩ := symmetric_origin hm hc o ht u
    have hz : π p = 0 := LinearMap.mem_ker.mp (hk.symm ▸ (show p ∈ K by
      rw [show K = _ from hj]; exact (lines_iff p).mpr hs))
    change Eval.Holds c x ↔ o.restMap (b.lowerAt (order x).1) π hK u = π 0
    rw [map_zero,o.rest_affine,o.restMap_apply _ _ _ _ hp,hz,zero_add,← LinearMap.mem_ker,
      hk,show K = _ from hj,lines_test,(slope_spec _ _ _).1]
    exact he x

#print axioms neutral

end Gruppen2048.Binary.Fourth.Layer.Start
