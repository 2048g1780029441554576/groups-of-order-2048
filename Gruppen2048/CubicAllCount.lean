module

public import Gruppen2048.CubicImageFiber
public import Gruppen2048.CubicAtMostSplit
public import Gruppen2048.CubicAllReps
public import Gruppen2048.CubicReframe
public import Gruppen2048.CubicReach

/-! Jeder stabile Unterraum der Dimension höchstens k liefert genau
|GL(k,2)| Paare aus einer Abbildung und einer passenden Quellenwirkung.
Die Differenz für zwei aufeinanderfolgende Dimensionen isoliert die
gewünschten Unterräume. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

theorem image_fiber (f : V →ₗ[F] V) (hf : Function.Injective f) (E : AtMost f k) :
    Nonempty ({u : Intertwiners f k // imageAt f k u = E} ≃ First k) := by
  obtain ⟨t,ht⟩ := reach E.val E.property.2
  let T : Onto k E.val := ⟨t,ht⟩
  have he (X : Onto k E.val) :
      Nonempty (Twist f X.val ≃ {D : First k // sourceMotion T D = X}) := by
    obtain ⟨L,hL⟩ := reframe T.val X.val (T.property.trans X.property.symm)
    have hs : Stable f (LinearMap.range X.val) := X.property.symm ▸ E.property.1
    obtain ⟨R,hR⟩ := reframe X.val (f.comp X.val) (range_comp_stable f hf X.val hs).symm
    exact ⟨twistEquiv T X f L R hL hR⟩
  exact ⟨(fiberOrder f E).trans ((Equiv.sigmaCongrRight (fun X => (he X).some)).trans
    (Equiv.sigmaFiberEquiv (sourceMotion T)))⟩

theorem all_card (f : V →ₗ[F] V) (hf : Function.Injective f) (k : ℕ) :
    Nat.card (Intertwiners f k) = Nat.card (AtMost f k) * frames k k := by
  let e : Intertwiners f k ≃ AtMost f k × First k :=
    (Equiv.sigmaFiberEquiv (imageAt f k)).symm.trans
      ((Equiv.sigmaCongrRight (fun E => (image_fiber f hf E).some)).trans
        (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_congr e,Nat.card_prod,basis_count]

theorem all_weighted (f : V →ₗ[F] V) (hf : Function.Injective f)
    {xs : List (First k × ℕ)} (hx : ClassList xs) :
    homSum f xs = Nat.card (AtMost f k) * frames k k := by
  rw [homSum_eq f hx,all_card f hf]

theorem planes_diff (f : V →ₗ[F] V) (hf : Function.Injective f)
    {xs : List (First (k+1) × ℕ)} (hx : ClassList xs)
    {ys : List (First k × ℕ)} (hy : ClassList ys) :
    Nat.card (Planes f (k+1)) =
      homSum f xs / frames (k+1) (k+1) - homSum f ys / frames k k := by
  have pos (n : ℕ) : 0 < frames n n := by
    let := finite_basis n
    rw [← basis_count]
    exact Nat.card_pos
  rw [all_weighted f hf hx,all_weighted f hf hy,Nat.mul_div_cancel _ (pos _),
    Nat.mul_div_cancel _ (pos _),atMost_succ,Nat.add_sub_cancel_left]

end Gruppen2048.Binary.Third.Interval
