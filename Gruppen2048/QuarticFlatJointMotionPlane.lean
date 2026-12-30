module

public import Gruppen2048.QuarticFlatJointMotion

/-! A rank check for the induced action on the linear factors of a flag. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

open Module

def sends (d r : ℕ) (ps js js' : List ℕ) :=
  boundedRank d (js' ++ image ps js) == r

theorem sends_iff (hp : DualColumns P gs)
    (hj : Span (Code.coordinates d) J js) (hj' : Span (Code.coordinates d) J' js')
    (hr : finrank F J = r) (hr' : finrank F J' = r) :
    sends d r gs js js' = true ↔ J.map (Code.pulled P).toLinearMap = J' := by
  rw [sends,beq_iff_eq,(hj'.append (hj.mapped (dual_cols hp))).rank]
  constructor
  · intro h
    have he := (Submodule.equivMapOfInjective _ (Code.pulled P).injective J).finrank_eq
    have ha := Submodule.eq_of_le_of_finrank_eq le_sup_left (hr'.trans h.symm)
    have hb := Submodule.eq_of_le_of_finrank_eq le_sup_right (he.symm.trans (hr.trans h.symm))
    exact hb.trans ha.symm
  intro h
  rw [h,sup_idem,hr']

def holdsFactors (d r c : ℕ) (js gs : List ℕ) :=
  applyBits gs c == c && sends d r gs js js

theorem holds_ok (hp : DualColumns P gs) (hj : Span (Code.coordinates d) (factorSpace f) js)
    (h : holdsFactors d r (covecCode f.val.1) js gs = true) :
    (∀ x, f.val.1 (P x) = f.val.1 x) ∧ (∀ q, advance P q ∈ f.val.2.val ↔ q ∈ f.val.2.val) := by
  rw [holdsFactors,Bool.and_eq_true,beq_iff_eq,character_ok hp,
    sends_iff hp hj hj (factors_rank f) (factors_rank f)] at h
  exact ⟨h.1,factors_move h.1 h.2⟩

theorem holds_self (hg : DualColumns g gs) (hj : Span (Code.coordinates d) (factorSpace f) js) :
    holdsFactors d r (covecCode f.val.1) js gs = true := by
  rw [holdsFactors,Bool.and_eq_true,beq_iff_eq,character_ok hg,
    sends_iff hg hj hj (factors_rank f) (factors_rank f)]
  refine ⟨f.property.2.1,Submodule.eq_of_le_of_finrank_eq ?_
    (Submodule.equivMapOfInjective _ (Code.pulled g).injective (factorSpace f)).finrank_eq.symm⟩
  rintro _ ⟨l,hl,rfl⟩
  exact factors_stable f l hl

end Gruppen2048.Binary.Fourth.Flat.Joint
