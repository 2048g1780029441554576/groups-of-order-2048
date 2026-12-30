module

public import Gruppen2048.CubicMovedSpace
public import Gruppen2048.CubicTensorTransport
public import Gruppen2048.CubicTensorFactor
public import Gruppen2048.CubicTensorLaw

/-! Die Wirkung der allgemeinen linearen Gruppe der ersten Schicht.
Die mittlere Basis tritt in der Bahnrelation nicht mehr auf. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

namespace Intrinsic

theorem ext {a b : Intrinsic d e} (ht : a.t = b.t) (hE : a.E = b.E) (hy : a.y = b.y) :
    a = b := by
  cases a
  cases b
  simp only at ht hE hy
  subst_vars
  rfl

def move (P : First d) (a : Intrinsic d e) : Intrinsic d e where
  t := tensorMove P a.t
  E := movedSpace P a.E
  y := movedDual P a.y
  dim := (movedSpace_dim _ _).trans a.dim
  inside := tensorMove_inside _ a.inside
  ok := tensorMove_law _ a.ok
  nz := tensorMove_nz _ a.nz
  vanish := movedSpace_le _ a.vanish
  flag := by
    rw [tensorMove_span]
    exact (supported_pullPair (P := P) (Y := dualFormEquiv a.y)
      (Y' := dualFormEquiv (movedDual P a.y)) (movedDual_form P a.y) _).mpr a.flag

instance action (d e : ℕ) : MulAction (First d) (Intrinsic d e) where
  smul := move
  one_smul a := ext (tensorMove_one a.t) (movedSpace_one a.E) (movedDual_one a.y)
  mul_smul P Q a := ext (tensorMove_mul P Q a.t) (movedSpace_mul P Q a.E) (movedDual_mul P Q a.y)

theorem move_iff (P : First d) (a b : Intrinsic d e) :
    P • a = b ↔ (movedSpace P a.E = b.E ∧ tensorMove P a.t = b.t) ∧ movedDual P a.y = b.y := by
  exact ⟨by rintro rfl; exact ⟨⟨rfl,rfl⟩,rfl⟩,fun ⟨⟨hE,ht⟩,hy⟩ => ext ht hE hy⟩

abbrev Types (d e : ℕ) := Quotient (MulAction.orbitRel (First d) (Intrinsic d e))

end Intrinsic

namespace DualLabel

theorem param_iff (A : Datum d e 1) (y : Coval d) :
    (∀ U T, y (motionMap A.s A.S A.B (U,T)) = 0) ↔
      middleSpace A.s ≤ LinearMap.ker y ∧
        supported (dualFormEquiv y) (tensorSpan (tensorFn A.s A.S A.B)) := by
  rw [dual_motion_iff,middle_ker_iff,tensor_span]
  exact and_congr_right fun _ => (A.supported_iff (dualFormEquiv y)).symm

def forget (a : DualLabel d e) : Intrinsic d e where
  t := tensorFn a.1.s a.1.S a.1.B
  E := middleSpace a.1.s
  y := a.2.val
  dim := middle_finrank _
  inside := tensor_inside _ _ _
  ok := a.1.tensor_law
  nz := by rw [tensor_span]; exact a.1.support_nonzero
  vanish := ((param_iff _ _).mp a.2.property).1
  flag := ((param_iff _ _).mp a.2.property).2

theorem forget_onto : Function.Surjective (forget (d := d) (e := e)) := by
  rintro ⟨t,E,y,hE,hi,ho,hn,hv,hf⟩
  obtain ⟨s,rfl⟩ := middle_all E hE
  obtain ⟨S,B,rfl⟩ := tensor_factor s t hi
  rw [tensor_span] at hn
  let A : Datum d e 1 := ⟨s,S,B,(tensor_law_iff _ _ _).mp ho,(full_iff_support _ _).mpr hn⟩
  exact ⟨⟨A,⟨y,(param_iff A y).mpr ⟨hv,hf⟩⟩⟩,rfl⟩

theorem forget_iff (a b : DualLabel d e) :
    a.Related b ↔ ∃ P : First d, P • a.forget = b.forget := by
  rw [related_iff]
  constructor
  · rintro ⟨g,p,h⟩
    exact ⟨g.1,(Intrinsic.move_iff _ _ _).mpr ⟨(tensor_move_iff _ _ _).mpr ⟨g,rfl,p⟩,h⟩⟩
  · rintro ⟨P,hP⟩
    obtain ⟨h,h'⟩ := (Intrinsic.move_iff _ _ _).mp hP
    obtain ⟨g,rfl,p⟩ := (tensor_move_iff a.1 b.1 P).mp h
    exact ⟨g,p,h'⟩

theorem forget_eq (a b : DualLabel d e) :
    a.Related b ↔ Quotient.mk (MulAction.orbitRel (First d) (Intrinsic d e)) a.forget =
      Quotient.mk _ b.forget := by
  rw [eq_comm,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff,forget_iff]

def forgetClass : Types d e → Intrinsic.Types d e :=
  Quotient.lift (fun a : DualLabel d e => Quotient.mk _ a.forget)
    (fun a b h => (forget_eq a b).mp h)

theorem profile_intrinsic (hs : d+e+1 = 11) (hd : 0 < d) (he : 0 < e) :
    profileCount [d,e,1] = Nat.card (Intrinsic.Types d e) := by
  rw [profile_dual hs hd he]
  have hi : Function.Injective (forgetClass (d := d) (e := e)) := by
    intro x y
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    obtain ⟨b,rfl⟩ := Quotient.exists_rep y
    exact fun h => (cls_eq _ _).mpr ((forget_eq a b).mpr h)
  have ht : Function.Surjective (forgetClass (d := d) (e := e)) := by
    intro x
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    obtain ⟨b,rfl⟩ := forget_onto a
    exact ⟨cls b,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective forgetClass ⟨hi,ht⟩)

end DualLabel

end Gruppen2048.Binary.Third
