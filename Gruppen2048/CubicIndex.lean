module

public import Gruppen2048.CubicInterval

/-! Die Fixpunktzahl als Summe über ein Funktional y und eine
Tensorabbildung t. Erst im inneren Summanden wird ein stabiler
Unterraum zwischen den Zeilen von t und dem Kern von y gezählt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} {P : First d}

theorem stable_iff (P : First d) (E : Submodule F (Coeffs d)) :
    Stable (changeCoeffs P 1) E ↔ movedSpace P E = E := by
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq _ (movedSpace_dim P E)
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  · intro h x hx
    exact h.le (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

structure Index (P : First d) (e : ℕ) where
  y : Coval d
  t : TensorFn d
  hy : movedDual P y = y
  ht : tensorMove P t = t
  quad : tensorIn t ⊤
  law : tensorLaw t
  nonzero : tensorSpan t ≠ ⊥
  flag : supported (dualFormEquiv y) (tensorSpan t)
  le : tensorRows t ≤ LinearMap.ker y
  small : Module.finrank F (tensorRows t) ≤ e

instance finite_index (P : First d) (e : ℕ) : Finite (Index P e) := by
  have : Finite (Covec d) :=
    Finite.of_injective (fun m : Covec d => (m : Vec d → F)) DFunLike.coe_injective
  apply Finite.of_injective (fun i : Index P e => (i.y,i.t))
  rintro ⟨_,_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_,_⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

namespace Index

variable (i : Index P e)

abbrev Spaces := Between (changeCoeffs P 1) (tensorRows i.t) (LinearMap.ker i.y) e

theorem upper : Stable (changeCoeffs P 1) (LinearMap.ker i.y) := by
  intro x hx
  rw [LinearMap.mem_ker, (movedDual_iff _ _ _).mp i.hy]
  exact hx

theorem lower : Stable (changeCoeffs P 1) (tensorRows i.t) := by
  have h := tensorMove_inside P ((tensor_in_iff i.t (tensorRows i.t)).mpr ⟨i.quad,le_rfl⟩)
  rw [i.ht] at h
  have hle := ((tensor_in_iff _ _).mp h).2
  exact (stable_iff _ _).mpr (Submodule.eq_of_le_of_finrank_eq hle
    (movedSpace_dim P (tensorRows i.t)).symm).symm

def assemble (E : i.Spaces) : MulAction.fixedBy (Intrinsic d e) P := by
  let a : Intrinsic d e := ⟨i.t,E.val,i.y,E.property.2.2.2,
    (tensor_in_iff i.t E.val).mpr ⟨i.quad,E.property.1⟩,i.law,i.nonzero,E.property.2.1,i.flag⟩
  exact ⟨a,(move_iff P a a).mpr ⟨⟨(stable_iff P _).mp E.property.2.2.1,i.ht⟩,i.hy⟩⟩

end Index

def split (z : MulAction.fixedBy (Intrinsic d e) P) : Σ i : Index P e, i.Spaces := by
  obtain ⟨⟨hE,ht⟩,hy⟩ := (move_iff P _ _).mp z.property
  obtain ⟨hQ,hI⟩ := (tensor_in_iff _ _).mp z.val.inside
  let i : Index P e := ⟨z.val.y,z.val.t,hy,ht,hQ,z.val.ok,z.val.nz,z.val.flag,
    hI.trans z.val.vanish,(Submodule.finrank_mono hI).trans_eq z.val.dim⟩
  exact ⟨i,z.val.E,hI,z.val.vanish,(stable_iff _ _).mpr hE,z.val.dim⟩

def splitEquiv (P : First d) (e : ℕ) :
    MulAction.fixedBy (Intrinsic d e) P ≃ Σ i : Index P e, i.Spaces where
  toFun := split
  invFun x := x.1.assemble x.2
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def indexSum (P : First d) (e : ℕ) : ℕ :=
  let := Fintype.ofFinite (Index P e)
  ∑ i : Index P e, Nat.card i.Spaces

theorem contribution_sum (P : First d) (e : ℕ) : contribution e P = indexSum P e := by
  classical
  let := Fintype.ofFinite (Index P e)
  let : ∀ i : Index P e, Fintype i.Spaces := fun _ => Fintype.ofFinite _
  rw [contribution,Nat.card_congr (splitEquiv P e)]
  unfold indexSum
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

end Gruppen2048.Binary.Third.Intrinsic
