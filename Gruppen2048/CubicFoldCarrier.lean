module

public import Gruppen2048.CubicFoldBelow

/-! Die Einträge einer Liste können einen beliebigen Unterraum
des Ziels erzeugen. Ihre Unabhängigkeit wird gesondert geprüft. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

noncomputable def targetCodec (d : ℕ) : Target d ≃ₗ[F] Vec (d+1) :=
  LinearEquiv.ofBijective (targetMap d) (targetMap_bijective d)

noncomputable def carrier (d : ℕ) (us : List ℕ) : Submodule F (Target d) :=
  Submodule.span F (vectors (targetCodec d) us)

noncomputable def basisAt (d : ℕ) (us : List ℕ) (j : Fin us.length) : Target d :=
  (targetCodec d).symm (unpack (d+1) us[j.val]!)

theorem basisAt_unpack (d : ℕ) (us : List ℕ) (j : Fin us.length) :
    unpack (d+1) us[j.val]! = targetMap d (basisAt d us j) :=
  ((targetCodec d).apply_symm_apply _).symm

theorem carrier_range (d : ℕ) (us : List ℕ) :
    carrier d us = Submodule.span F (Set.range (basisAt d us)) := by
  apply congrArg (Submodule.span F)
  ext w
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨j,hj⟩,(targetMap_injective d) ?_⟩
    rw [← basisAt_unpack]
    change unpack (d+1) us[j]! = _
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    exact he.symm
  · rintro ⟨j,rfl⟩
    refine ⟨us[j.val]!,?_,(basisAt_unpack d us j).symm⟩
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem j.isLt,Option.getD_some]
    exact List.getElem_mem j.isLt

theorem carrier_rank (d : ℕ) (us : List ℕ) :
    boundedRank (d+1) us = Module.finrank F (carrier d us) := vectors_rank (targetCodec d) us

end Gruppen2048.Binary.Third.Pairing.Fold
