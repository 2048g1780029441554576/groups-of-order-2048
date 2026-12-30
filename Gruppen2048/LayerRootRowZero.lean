module

public import Gruppen2048.LayerRootRowIdentity

/-! No offsets need to be evaluated if the space of upper translations is
already spanned by the changes of sections. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing Third.Support Third.Pairing.Fold Fast Packed Start Orb Probe

variable {d e h k m n l s t : ℕ} {A : Datum d e h} {r : Next A k}
    {G : Grid d k m} {js : List ℕ}
    {cs : Fin n → Column d e h k} {us : Fin l → Params d e h k}

theorem trivialTop (o : Start r) (a : BasisTest r (frees cs) (combine us) s t)
    (hj : G.Cert (J A.s 1 r.T r.C) js) (p : Sym r) (c : Eval.Code) (ps : List ℕ)
    (hp : Encodes p.val ps) (hid : ∀ i : Fin d, unpack d ps[i.val]! = unit i)
    (hr : c.r = l) (hlen : c.cols.length = n + l) (hzero : c.m = 0)
    (hjs : ∀ w ∈ js, w < 2 ^ m) (hrk : 0 + bitRank js = m) : o.Explains p c := by
  have hp1 : p = 1 := Subtype.ext (encodes_eq hp ⟨hp.1,hp.2.1,fun i => (hid i).symm⟩)
  subst p
  subst l
  let ord : Vec c.cols.length ≃ Vec n × Vec c.r := (Equiv.arrowCongr
    (Fin.castOrderIso hlen).toEquiv (Equiv.refl _)).trans (unpairBits n c.r)
  have hk1 : kernelAt r 1 (MulEquiv.refl _) = J A.s 1 r.T r.C := by
    have hz : deltaTop (1 : First d) (MulEquiv.refl (V k)) = 0 := by
      apply LinearMap.ext
      intro x
      simp only [deltaTop,LinearMap.sub_apply,LinearMap.id_apply,top_one,sub_self,LinearMap.zero_apply]
    change J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop (1 : First d) (MulEquiv.refl (V k))) = _
    rw [hz,LinearMap.range_zero,sup_bot_eq]
  have hdim := hj.dim hjs hrk
  refine o.explains_by_offset (1 : Sym r) (OnTop.one ⟨A,r⟩) c
    a.lowerAt (Table.restLin a) (fun _ => 0) ord (a.cells o).1 ?_ a.rest_onto ?_
    (by rw [hk1,hzero]; exact hdim) ?_
  · intro z _
    obtain ⟨i,hi⟩ := (a.cells o).2 (o.projectCell z)
    exact ⟨i,(o.projectCell_eq z _).mp hi.symm⟩
  · intro i
    exact ⟨0,by rw [one_smul,add_zero]⟩
  · intro x
    dsimp only
    intro q _
    rw [hk1]
    constructor
    · intro _
      haveI := Module.finrank_zero_iff.mp hdim
      exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
    · intro _
      exact funext fun i => False.elim (by have := i.isLt; omega)

#print axioms trivialTop
end Gruppen2048.Binary.Fourth.Layer.Symbol
