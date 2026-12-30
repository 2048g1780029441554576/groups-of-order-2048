module

public import Gruppen2048.LayerChain

/-! Die Matrix auf dem Ausgaberaum muss nicht ausgerechnet werden.
Ein Test auf Zugehörigkeit zu J + Bild(delta) genügt. Die obere
Verschiebung darf bei einem beliebigen Punkt der Zelle abgelesen werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

attribute [local instance] restGroup

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    (o : Start r) (P : Sym r) {U : V k ≃* V k}
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U)

abbrev kernelAt (r : Next A k) (P : Sym r) (U : V k ≃* V k) :=
  J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop P.val U)

include ht in
theorem explains_by_offset {n : ℕ} (c : Eval.Code) (v : Vec n → Lower r)
    (w : Vec c.r →ₗ[F] Rest r)
    (b : Vec n → Pair d → Vec k)
    (order : Vec c.cols.length ≃ Vec n × Vec c.r)
    (hi : Function.Injective (fun i => o.indexOf (v i)))
    (hs : ∀ z : Points r, P • z = z → ∃ i, z ∈ o.cell (v i))
    (hw : Function.Surjective w)
    (hb : ∀ i, ∃ l, P • o.classOf (v i,l) = o.classOf (v i,l+b i))
    (hd : Module.finrank F ((Pair d → Vec k) ⧸ kernelAt r P U) = c.m)
    (he : ∀ x, let i := (order x).1
               let t := w (order x).2
               ∀ p, o.Offset (v i) t.val.1 t.val.2.1 p →
                 (Eval.Holds c x ↔ p - b i ∈ kernelAt r P U)) :
    o.Explains P c := by
  let K := kernelAt r P U
  have hd' : Module.finrank F ((Pair d → Vec k) ⧸ K) = Module.finrank F (Vec c.m) := by
    rw [Module.finrank_fin_fun]; exact hd
  let f := Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd')
  let π := f.toLinearMap.comp K.mkQ
  have hk : LinearMap.ker π = K := by
    ext x
    rw [LinearMap.mem_ker]
    change f (K.mkQ x) = 0 ↔ _
    rw [map_eq_zero_iff f f.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have hK : J A.s 1 r.T r.C ≤ LinearMap.ker π := le_sup_left.trans hk.ge
  choose l hl using hb
  let b' := fun i => b i - deltaTop P.val U (l i)
  refine Explains.projected {
    n := n, U := U, ht := ht, v := v, b := b', π := π
    R := fun i => (o.restMap (v i) π hK).comp w
    order := order, separated := hi, complete := hs
    shift := ?_, onto := f.surjective.comp K.mkQ_surjective, kernel := hk
    image := ?_, equations := ?_ }
  · intro i
    have hh := o.affine P ht (hl i) (-l i)
    rw [add_neg_cancel,map_neg] at hh
    have hbe : b' i = l i + b i + -topLinear P.val U (l i) := by
      simp only [b',deltaTop,LinearMap.sub_apply,LinearMap.id_apply]
      abel
    rw [hbe]
    exact hh
  · intro i
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr hw,Submodule.map_top,o.rest_image]
  · intro x
    let i := (order x).1
    let t := w (order x).2
    obtain ⟨p,hp⟩ := o.has_offset (v i) t
    have hD : LinearMap.range (deltaTop P.val U) ≤ K := le_sup_right
    have h0 : π (deltaTop P.val U (l i)) = 0 :=
      LinearMap.mem_ker.mp (hk.ge (hD (LinearMap.mem_range_self _ _)))
    change Eval.Holds c x ↔ o.restMap (v i) π hK t = π (b i - deltaTop P.val U (l i))
    rw [o.restMap_apply _ _ _ _ hp,map_sub,h0,sub_zero,← sub_eq_zero,← map_sub,
      ← LinearMap.mem_ker,hk]
    exact he x p hp

#print axioms explains_by_offset

end Gruppen2048.Binary.Fourth.Layer.Start
