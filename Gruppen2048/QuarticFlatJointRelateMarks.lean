module

public import Gruppen2048.QuarticFlatJointRelate

/-! Transporting the stable labels independently of their extensions away from the kernel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

theorem Match.stable (h : Match P B C M M') (hc : ∀ x, C' (P x) = C x)
    (hg : ∀ x, C (g x) = C x) (hp : ∀ x, g (P x) = P (g x)) (hb : ∀ z, K' (B z) = B (K z))
    (hm : MarkMove g C M K) : MarkMove g C' M' K' := by
  constructor
  · intro z
    obtain ⟨z,rfl⟩ := B.surjective z
    rw [hb,h.square,h.square,hm.1]
  intro x hx z
  obtain ⟨x,rfl⟩ := P.surjective x
  obtain ⟨z,rfl⟩ := B.surjective z
  rw [hc] at hx
  rw [hp,hb,h.mark _ ((hg x).trans hx),hm.2 _ hx,h.mark x hx]

def changeMark (P : BasisChange d) (B : BasisChange k) : Marks d k ≃ₗ[F] Marks d k :=
  LinearEquiv.arrowCongr B ((Code.pulled P).prodCongr (LinearEquiv.refl F F))

theorem changeMark_eq (P : BasisChange d) (B : BasisChange k) (M : Marks d k) (z) :
    changeMark P B M z = pullPair P (M (B.symm z)) := rfl

theorem changeMark_match (P : BasisChange d) (B : BasisChange k) (C : Covec d) (M : Marks d k) :
    Match P B C M (changeMark P B M) := by
  constructor
  · intro z
    rw [changeMark_eq,B.symm_apply_apply]
    rfl
  intro x _ z
  rw [changeMark_eq,B.symm_apply_apply]
  change (M z).1 (P.symm (P x)) = _
  rw [P.symm_apply_apply]

def labelChange (hc : ∀ x, C' (P x) = C x) (hg : ∀ x, C (g x) = C x)
    (hp : ∀ x, g (P x) = P (g x)) (hb : ∀ z, K' (B z) = B (K z)) :
    Labels g C K ≃ Labels g C' K' := by
  refine Equiv.subtypeEquiv (changeMark P B).toEquiv fun M => ⟨?_,?_⟩
  · exact (changeMark_match P B C M).stable hc hg hp hb
  intro hm
  have hc' (x) : C (P.symm x) = C' x := by rw [← hc,P.apply_symm_apply]
  have hg' (x) : C' (g x) = C' x := by
    obtain ⟨x,rfl⟩ := P.surjective x
    rw [hp,hc,hc,hg]
  have hp' (x) : g (P.symm x) = P.symm (g x) := by
    apply P.injective
    rw [← hp,P.apply_symm_apply,P.apply_symm_apply]
  have hb' (x) : K (B.symm x) = B.symm (K' x) := by
    apply B.injective
    rw [← hb,B.apply_symm_apply,B.apply_symm_apply]
  have he := (changeMark_match P.symm B.symm C' (changeMark P B M)).stable hc' hg' hp' hb' hm
  change MarkMove g C ((changeMark P B).symm (changeMark P B M)) K at he
  rwa [LinearEquiv.symm_apply_apply] at he

end Gruppen2048.Binary.Fourth.Flat.Joint
