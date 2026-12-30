module

public import Gruppen2048.CubicAtMost

/-! Die Faser zu einem festen Bild wird zunächst nach den Abbildungen
mit diesem Bild geordnet. Jede davon liefert eine Gleichung in der
linearen Gruppe der Quelle. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

abbrev Onto (k : ℕ) (E : Submodule F V) :=
  {X : Vec k →ₗ[F] V // LinearMap.range X = E}

abbrev Twist (f : V →ₗ[F] V) (X : Vec k →ₗ[F] V) :=
  {A : First k // ∀ v, f (X v) = X (A v)}

def fiberOrder (f : V →ₗ[F] V) (E : AtMost f k) :
    {u : Intertwiners f k // imageAt f k u = E} ≃
      Σ X : Onto k E.val, Twist f X.val where
  toFun u := ⟨⟨u.val.2.val,congrArg Subtype.val u.property⟩,u.val.1,u.val.2.property⟩
  invFun u := ⟨⟨u.2.val,u.1.val,u.2.property⟩,Subtype.ext u.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sourceMotion {E : Submodule F V} (T : Onto k E) (D : First k) : Onto k E :=
  ⟨T.val.comp D.toLinearMap,by
    refine Eq.trans ?_ T.property
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨D u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨D.symm u, by change T.val (D (D.symm u)) = T.val u; rw [D.apply_symm_apply]⟩⟩

/-- Durch zwei Basiswechsel wird aus der Bedingung für einen Endomorphismus
die Bedingung, eine feste Surjektion in eine andere zu überführen. -/
def twistEquiv {E : Submodule F V} (T X : Onto k E) (f : V →ₗ[F] V)
    (L R : First k) (hl : ∀ v, T.val (L v) = X.val v)
    (hr : ∀ v, X.val (R v) = f (X.val v)) :
    Twist f X.val ≃ {D : First k // sourceMotion T D = X} where
  toFun A := ⟨(R.symm.trans A.val).trans L,by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change T.val (L (A.val (R.symm v))) = X.val v
    rw [hl,← A.property,← hr,R.apply_symm_apply]⟩
  invFun D := ⟨(R.trans D.val).trans L.symm,by
    intro v
    have hh := D.property
    have hd : T.val (D.val (R v)) = X.val (R v) :=
      congrArg (fun Z : Onto k E => Z.val (R v)) hh
    change f (X.val v) = X.val (L.symm (D.val (R v)))
    rw [← hl (L.symm _),L.apply_symm_apply,hd,hr]⟩
  left_inv A := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change L.symm (L (A.val (R.symm (R v)))) = A.val v
    rw [L.symm_apply_apply,R.symm_apply_apply]
  right_inv D := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change L (L.symm (D.val (R (R.symm v)))) = D.val v
    rw [L.apply_symm_apply,R.apply_symm_apply]

end Gruppen2048.Binary.Third.Interval
