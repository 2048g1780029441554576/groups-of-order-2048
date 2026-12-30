module

public import Gruppen2048.QuarticFlatJointFlags
public import Gruppen2048.QuarticFlatJointTranspose

/-! Coordinated changes of the parent space, the radical and the lifts of marks. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

def advance (P : BasisChange d) : Coeffs d ≃ₗ[F] Coeffs d where
  toLinearMap := changeCoeffs P 1
  invFun := changeCoeffs P.symm 1
  left_inv := changeColumns_symm_left P 1
  right_inv := changeColumns_symm_right P 1

theorem advance_value (P : BasisChange d) (q : Coeffs d) (x) :
    Scalar.value (advance P q) (P x) = Scalar.value q x := change_value P q x

theorem advance_comm (h : ∀ x, g (P x) = P (g x)) (q : Coeffs d) :
    changeCoeffs g 1 (advance P q) = advance P (changeCoeffs g 1 q) := by
  apply Scalar.ext
  intro v
  obtain ⟨x,rfl⟩ := P.surjective v
  obtain ⟨x,rfl⟩ := g.surjective x
  rw [advance_value,change_value,← h,change_value,advance_value]

structure Match (P : BasisChange d) (B : BasisChange k) (C : Covec d)
    (M M' : Marks d k) : Prop where
  square : ∀ z, (M' (B z)).2 = (M z).2
  mark : ∀ x, C x = 0 → ∀ z, (M' (B z)).1 (P x) = (M z).1 x

structure Related (g P : BasisChange d) (C C' : Covec d) (X X' : Floor d r)
    (K K' B : BasisChange k) (M M' : Marks d k) : Prop extends Match P B C M M' where
  comm : ∀ x, g (P x) = P (g x)
  rad : ∀ z, K' (B z) = B (K z)
  char : ∀ x, C' (P x) = C x
  lower : ∀ q, advance P q ∈ X'.val ↔ q ∈ X.val

theorem Related.symm (h : Related g P C C' X X' K K' B M M') :
    Related g P.symm C' C X' X K' K B.symm M' M := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨z,rfl⟩ := B.surjective z
    rw [B.symm_apply_apply,h.square]
  · intro x hx z
    obtain ⟨x,rfl⟩ := P.surjective x
    obtain ⟨z,rfl⟩ := B.surjective z
    rw [h.char] at hx
    rw [B.symm_apply_apply,P.symm_apply_apply,h.mark x hx]
  · intro x
    apply P.injective
    rw [← h.comm,P.apply_symm_apply,P.apply_symm_apply]
  · intro z
    apply B.injective
    rw [← h.rad,B.apply_symm_apply,B.apply_symm_apply]
  · intro x
    rw [← h.char,P.apply_symm_apply]
  intro q
  change (advance P).symm q ∈ X.val ↔ _
  rw [← h.lower,(advance P).apply_symm_apply]

theorem Related.dual (h : Related g P C C' X X' K K' B M M') (z) :
    Code.dual K' (Code.dual B z) = Code.dual B (Code.dual K z) := by
  have he : K' * B = B * K := LinearEquiv.ext h.rad
  have hh := congrArg (Code.contra k) he
  rw [map_mul,map_mul] at hh
  exact DFunLike.congr_fun hh z

theorem Match.squares (h : Match P B C M M') :
    squareVec M' = Code.dual B (squareVec M) := by
  rw [squareVec,squareVec,Code.dual_apply]
  apply congrArg (Code.coordinates k)
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := B.surjective z
  change (M' (B z)).2 = (M (B.symm (B z))).2
  rw [B.symm_apply_apply,h.square]

end Gruppen2048.Binary.Fourth.Flat.Joint
