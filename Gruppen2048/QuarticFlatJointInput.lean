module

public import Gruppen2048.QuarticFlatJointOccupied
public import Gruppen2048.QuarticFlatJointCongruence

/-! The summation index after enforcing the action on the rows and removing the refinement. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

open Incidence

structure Input (g : BasisChange d) (r k : ℕ) where
  C : Covec d
  nz : C ≠ 0
  char : ∀ x, C (g x) = C x
  X : Floor d r
  below : X.val ≤ LinearMap.range (Pairing.pureLinear C)
  invariant : FloorStable g X
  K : BasisChange k
  M : Marks d k
  marked : MarkMove g C M K
  Q : Rows d k
  free : Free X Q
  rows : Congruent g X Q K
  law : partialLaw C (expand (markArray M Q))

namespace Input

variable (i : Input g r k)

theorem ext {i j : Input g r k} (hc : i.C = j.C) (hx : i.X = j.X)
    (hk : i.K = j.K) (hm : i.M = j.M) (hq : i.Q = j.Q) : i = j := by
  cases i; cases j
  simp only at *
  subst_vars
  rfl

instance finiteInput : Finite (Input g r k) := by
  let := Module.finite_of_finite F (M := Covec d)
  let := Module.finite_of_finite F (M := Rows d k)
  let := Module.finite_of_finite F (M := Marks d k)
  let := finite_basis k
  apply Finite.of_injective (fun t : Input g r k => (t.C,(t.X.val : Set (Coeffs d)),t.K,t.M,t.Q))
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact ext h.1 (Subtype.ext (SetLike.coe_injective h.2.1))
    h.2.2.1 h.2.2.2.1 h.2.2.2.2

noncomputable def axis := (axis_exists.mp i.invariant).choose

theorem axis_move : AxisMove g i.X i.axis := (axis_exists.mp i.invariant).choose_spec

noncomputable def shear := ((row_iff i.axis_move).mp i.rows).choose

theorem row_move : RowMove g i.X i.Q i.shear i.K := ((row_iff i.axis_move).mp i.rows).choose_spec

abbrev Forms := Quadratics i.M i.axis i.shear

noncomputable def choice (q : i.Forms) : Good g r k :=
  ⟨⟨i.C,i.nz,i.X,i.below,i.Q,i.free,i.M,i.law,q.val,q.property.1⟩,
    i.char,i.axis,i.shear,i.K,i.axis_move,i.row_move,i.marked,q.property.2⟩

theorem eq_of_choice {i j : Input g r k} {u : i.Forms} {v : j.Forms} (h : i.choice u = j.choice v) :
    i = j := by
  have hc : i.C = j.C := congrArg (fun z => z.val.C) h
  have hx : i.X = j.X := congrArg (fun z => z.val.X) h
  have hm : i.M = j.M := congrArg (fun z => z.val.M) h
  have hq : i.Q = j.Q := congrArg (fun z => z.val.Q) h
  refine ext hc hx ?_ hm hq
  have hh := i.rows
  rw [hx,hq] at hh
  exact hh.unique j.rows j.free

theorem choices_bijective :
    Function.Bijective (fun x : Σ i : Input g r k, i.Forms => x.1.choice x.2) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    obtain rfl := eq_of_choice h
    have hh : u = v := Subtype.ext (congrArg (fun z => z.val.q) h)
    rw [hh]
  rintro ⟨b,hc,H,S,K,ha,hr,hm,hf⟩
  let i : Input g r k := ⟨b.C,b.nz,hc,b.X,b.below,axis_exists.mpr ⟨H,ha⟩,K,b.M,hm,
    b.Q,b.free,(row_iff ha).mpr ⟨S,hr⟩,b.law⟩
  have hh : i.axis = H := axis_unique i.axis_move ha
  have hs : i.shear = S := i.row_move.unique hr
  have hu : FormMove i.M b.q i.axis i.shear := by rw [hh,hs]; exact hf
  exact ⟨⟨i,b.q,b.regular,hu⟩,rfl⟩

noncomputable def value :=
  Nat.card (Symplectic i.axis) * Nat.card (LiftRows g i.X i.M i.Q) * weight g i.C i.M i.Q

end Input

theorem mass_input (g : BasisChange d) (hr : 0 < r) (he : e = r + k) :
    mass g hr he = tally (fun i : Input g r k => i.value) := by
  let E := Equiv.ofBijective _ (Input.choices_bijective (g := g) (r := r) (k := k))
  rw [mass_good]
  have hh := tally_equiv E
    (fun z => weight g z.1.C z.1.M z.1.Q)
    (fun b => weight g b.val.C b.val.M b.val.Q) (fun _ => rfl)
  rw [← hh,tally_sigma]
  apply tally_congr
  intro i
  change tally (fun _ : i.Forms => weight g i.C i.M i.Q) = i.value
  rw [tally_const,Input.value,← factors i.axis_move i.row_move i.marked]

set_option Elab.async false in
#print axioms mass_input

end Gruppen2048.Binary.Fourth.Flat.Joint
