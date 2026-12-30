module

public import Gruppen2048.CubicIntervalLinear
public import Gruppen2048.CubicIntervalBases

/-! Jeder stabile Unterraum wird mit geordneter Basis gezählt.
Die Wirkung in dieser Basis ist eindeutig und wird nach
Konjugationsklassen zusammengefasst. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

def toFrame (f : V →ₗ[F] V) (x : Σ A : First k, Monos f A) : Based f k :=
  ⟨x.2.val,x.2.property.2,monos_range_stable f x.1 x.2⟩

theorem toFrame_bijective (f : V →ₗ[F] V) (hf : Function.Injective f) (k : ℕ) :
    Function.Bijective (toFrame (k := k) f) := by
  constructor
  · rintro ⟨A,⟨X,hX,hi⟩⟩ ⟨B,⟨Y,hY,hj⟩⟩ he
    have hh : X = Y := congrArg (fun z : Based f k => z.val) he
    subst Y
    have hAB : A = B := LinearEquiv.ext fun x => hi ((hX x).symm.trans (hY x))
    subst B
    rfl
  · intro X
    obtain ⟨A,hA,_⟩ := based_unique f hf X
    exact ⟨⟨A,⟨X.val,hA,X.property.1⟩⟩,rfl⟩

variable [Module.Finite F V]

theorem based_sum (f : V →ₗ[F] V) (hf : Function.Injective f) (k : ℕ)
    [Fintype (First k)] :
    Nat.card (Based f k) = ∑ A : First k, Nat.card (Monos f A) := by
  classical
  let : ∀ A : First k, Fintype (Monos f A) := fun _ => Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective _ (toFrame_bijective f hf k))]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

noncomputable def monoSum (f : V →ₗ[F] V) (xs : List (First k × ℕ)) :=
  (xs.map (fun x => x.2 * Nat.card (Monos f x.1))).sum

theorem based_weighted (f : V →ₗ[F] V) (hf : Function.Injective f)
    {xs : List (First k × ℕ)} (hx : ClassList xs) :
    monoSum f xs = Nat.card (Planes f k) * frames k k := by
  let := bases k
  rw [monoSum,← hx.sum_eq _ (monos_conj f),← based_sum f hf,based_card,← basis_count]

theorem planes_weighted (f : V →ₗ[F] V) (hf : Function.Injective f)
    {xs : List (First k × ℕ)} (hx : ClassList xs) :
    Nat.card (Planes f k) = monoSum f xs / frames k k := by
  have pos : 0 < frames k k := by
    let := finite_basis k
    rw [← basis_count]
    exact Nat.card_pos
  rw [based_weighted f hf hx,Nat.mul_div_cancel _ pos]

end Gruppen2048.Binary.Third.Interval
