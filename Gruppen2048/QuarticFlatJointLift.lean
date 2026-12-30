module

public import Gruppen2048.QuarticFlatJointForms

/-! Linear choices for a fixed polar form correspond exactly to lifts of the square row. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

noncomputable def axisEquiv (X : Floor d r) : Covec r ≃ₗ[F] X.val :=
  (Code.coordinates r).trans (chart X)

noncomputable def squareVec (M : Marks d k) := Code.coordinates k (rowSndForm.comp M)

theorem axis_value (X : Floor d r) (l : Covec r) (x) :
    Scalar.value (axisEquiv X l).val x = l (read (axisRows X) x) := by
  change Scalar.value (axisRows X (Code.coordinates r l)) x = _
  rw [read_value,dualVec,LinearEquiv.symm_apply_apply]

theorem square_value (M : Marks d k) (Q : Rows d k) (x) :
    Scalar.value (Q (squareVec M)) x = (M (read Q x)).2 := by
  rw [read_value,squareVec,dualVec,LinearEquiv.symm_apply_apply]
  rfl

theorem axis_ext {l m : Covec r} (X : Floor d r)
    (h : ∀ x, l (read (axisRows X) x) = m (read (axisRows X) x)) : l = m :=
  (axisEquiv X).injective (Subtype.ext (Scalar.ext fun x => by rw [axis_value,axis_value,h]))

theorem change_fixed (g : BasisChange d) (q : Coeffs d) :
    changeCoeffs g 1 q = q ↔ ∀ x, Scalar.value q (g x) = Scalar.value q x := by
  have he (x) : Scalar.value (changeCoeffs g 1 q) (g x) = Scalar.value q x := by
    change toField (diag (changeColumns g 1 q) (g x)) = _
    rw [changeColumns_diag]; rfl
  constructor
  · intro h x
    rw [← he x,h]
  intro h
  apply Scalar.ext
  intro x
  obtain ⟨v,rfl⟩ := g.surjective x
  exact (he _).trans (h _).symm

abbrev LiftRows (g : BasisChange d) (X : Floor d r) (M : Marks d k) (Q : Rows d k) :=
  {z : X.val // changeCoeffs g 1 (Q (squareVec M) + z.val) = Q (squareVec M) + z.val}

theorem lift_count {C : Covec d} (ha : AxisMove g X H) (hr : RowMove g X Q S K)
    (hm : MarkMove g C M K) :
    Nat.card (Choices M H S) = Nat.card (LiftRows g X M Q) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (axisEquiv X)
  intro l
  rw [change_fixed]
  have he (x) : Scalar.value (Q (squareVec M) + (axisEquiv X l).val) (g x) =
      Scalar.value (Q (squareVec M) + (axisEquiv X l).val) x ↔
      l (H (read (axisRows X) x)) + (M (S (read (axisRows X) x))).2 = l (read (axisRows X) x) := by
    rw [Scalar.add,Scalar.add,axis_value,axis_value,square_value,square_value,ha _,hr _,
      map_add,Prod.snd_add,hm.1,add_comm _ (l (H _)),add_comm _ (l (read _ x)),
      ← add_assoc,add_right_cancel_iff]
  refine ⟨fun h x => (he x).mpr (h _),fun h => ?_⟩
  let f := l.comp H.toLinearMap + rowSndForm.comp (M.comp S)
  have hh : f = l := axis_ext X (fun x => (he x).mp (h x))
  exact fun v => LinearMap.congr_fun hh v

end Gruppen2048.Binary.Fourth.Flat.Joint
