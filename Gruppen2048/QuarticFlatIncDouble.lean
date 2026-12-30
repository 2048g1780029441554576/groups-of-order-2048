module

public import Gruppen2048.QuarticFlatIncThrough

/-! Double counting nonzero marked vectors in stable planes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {D : V →ₗ[F] V} {x y : V}

open scoped Classical

abbrev NZ (U : Submodule F V) := {x : V // x ∈ U ∧ x ≠ 0}

noncomputable def meetSize (U S : Submodule F V) := Nat.card (U ⊓ S : Submodule F V)

theorem tally_if {A : Type} [Finite A] (p : A → Prop) [DecidablePred p] (f : A → ℕ) :
    tally (fun a => if p a then f a else 0) = tally (fun a : {x // p x} => f a.val) := by
  rw [tally_split p]
  have hh (a : {x // ¬p x}) : (if p a.val then f a.val else 0) = 0 := ite_eq_right a.property
  simp only [ite_eq_left (Subtype.property _),hh,tally_const,
    mul_zero,add_zero]

theorem test_sum (U S : Submodule F V) (c : ℕ) :
    tally (fun x : NZ U => test S x.val c) = (meetSize U S - 1) * c := by
  let e : {x : NZ U // x.val ∈ S} ≃ NZ (U ⊓ S) :=
    ⟨fun x => ⟨_,⟨x.val.property.1,x.property⟩,x.val.property.2⟩,
      fun x => ⟨⟨_,x.property.1.1,x.property.2⟩,x.property.1.2⟩,fun _ => rfl,fun _ => rfl⟩
  unfold test
  rw [tally_if (fun x : NZ U => x.val ∈ S) (fun _ => c),tally_const,Nat.card_congr e,meetSize,
    ← without_zero (U ⊓ S),Nat.add_sub_cancel]

noncomputable def marked (D : V →ₗ[F] V) (w : ℕ → ℕ) (U : Submodule F V) :=
  tally fun J : Plane D => (meetSize U J.val - 1) * w (degree J)

theorem marked_eq (D : V →ₗ[F] V) (w : ℕ → ℕ) (U : Submodule F V) :
    marked D w U = tally (fun x : NZ U => throughSum D w x.val) := by
  let A := Σ J : Plane D, NZ (U ⊓ J.val)
  let B := Σ x : NZ U, Through D x.val
  let e : A ≃ B :=
    ⟨fun z => ⟨⟨_,z.2.property.1.1,z.2.property.2⟩,z.1,z.2.property.1.2⟩,
      fun z => ⟨z.2.val,_,⟨z.1.property.1,z.2.property⟩,z.1.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  have he := tally_equiv e (fun z => w (degree z.1)) (fun z => w (degree z.2.val)) (fun _ => rfl)
  rw [tally_sigma,tally_sigma (T := fun x : NZ U => Through D x.val)] at he
  unfold throughSum
  rw [← he]
  apply tally_congr
  intro J
  dsimp only
  rw [tally_const,meetSize,← without_zero (U ⊓ J.val),Nat.add_sub_cancel]

theorem double_count (r : Regular D) (w : ℕ → ℕ) (U : Submodule F V) :
    marked D w U * 2 + (meetSize U (LinearMap.ker D)-1) * (2*w 2) =
      (meetSize U (LinearMap.ker D)-1) * ((Nat.card (LinearMap.ker D)-2) * w 4) +
      (meetSize U (root D)-1) * (Nat.card (LinearMap.ker D) * w 2) +
      (meetSize U (LinearMap.ker (square D))-1) * (2*w 2) +
      (meetSize U (LinearMap.ker (cycle D))-1) * (2*w 1) := by
  have h := tally_congr (fun x : NZ U => through r w x.property.2)
  simp only [tally_add,tally_mul,test_sum] at h
  rw [marked_eq]
  exact h

end Gruppen2048.Binary.Fourth.Flat.Incidence
