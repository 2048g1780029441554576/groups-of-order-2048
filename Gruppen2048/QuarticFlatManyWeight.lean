module

public import Gruppen2048.QuarticFlatManyKey

/-! The fixed-sheet weight of an occupied stratum and the multiplicity formula for marked families. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing Code Incidence

variable {d e : ℕ} {a a' : Base d e} {p : Data a} {p' : Data a'}
    {g : BasisChange d} {B : BasisChange e} {j : a.Q → a.Q → F} {k : a'.Q → a'.Q → F}

theorem space_stable (hj : Realizes p j) (hf : g • hj.code.sheet = hj.code.sheet) :
    p.space ≤ p.space.comap (changeCoeffs g 1) := by
  intro q hq
  have hh := congrArg (fun u => g • u) ((hj.offset_eq q 0).mpr (by rwa [sub_zero]))
  rw [Code.shift_move,Code.shift_move,hf,hj.offset_eq,map_zero,sub_zero] at hh
  exact hh

noncomputable def size (g : BasisChange d) (s : Strata d e) : ℕ :=
  Nat.card {x : Fixed e g // stratum x.val = s}

theorem size_eq (h : Move p p g B) : size g p.key = p.weight g := by
  obtain ⟨o⟩ := origin_exists p
  let hj := o.realizes
  have hf := (Code.fixed_iff _ g).mpr (h.fixed o)
  let hs := space_stable hj hf
  let E : {x : Fixed e g // stratum x.val = p.key} ≃ {u : Fibre p.key // g • u.val = u.val} :=
    { toFun := fun x => ⟨⟨x.val.val,x.property.symm⟩,x.val.property⟩
      invFun := fun u => ⟨⟨u.val.val,u.property⟩,u.val.property.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [size,Nat.card_congr E,Data.weight,← Chain.quotient_fixed _ _ hs]
  apply Eq.symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (parametrize hj)
  intro x
  obtain ⟨q,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change p.space.mkQ (changeCoeffs g 1 q) = p.space.mkQ q ↔
    g • Code.shift q hj.code.sheet = Code.shift q hj.code.sheet
  rw [Code.shift_move,hf,hj.offset_eq]
  exact Submodule.Quotient.eq _

theorem size_zero (s : Strata d e) (h : ¬Hit g s) : size g s = 0 := by
  let : IsEmpty {x : Fixed e g // stratum x.val = s} := ⟨fun x => h ⟨x.val,x.property⟩⟩
  simp [size]

theorem covers (s : Strata d e) : ∃ (a : Base d e) (p : Data a), p.key = s := by
  obtain ⟨u,rfl⟩ := Quotient.exists_rep s
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  obtain ⟨p,hp⟩ := extract x.law x.strong
  exact ⟨_,p,hp.key⟩

theorem count_family {A : Type} [Finite A] (f : A → Strata d e) (g : BasisChange d) :
    tally (fun u : A => size g (f u)) =
      tally (fun x : Fixed e g => Nat.card {u : A // f u = stratum x.val}) := by
  let E : (Σ u : A, {x : Fixed e g // stratum x.val = f u}) ≃
      (Σ x : Fixed e g, {u : A // f u = stratum x.val}) :=
    { toFun := fun u => ⟨u.2.val,u.1,u.2.property.symm⟩
      invFun := fun x => ⟨x.2.val,x.1,x.2.property.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (Fixed e g)
  have he := Nat.card_congr E
  rw [Nat.card_sigma,Nat.card_sigma] at he
  exact he

set_option Elab.async false in
#print axioms size_eq

end Gruppen2048.Binary.Fourth.Flat.Base.Many
