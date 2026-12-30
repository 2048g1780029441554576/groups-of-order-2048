module

public import Gruppen2048.CubicWideEnlargement
public import Gruppen2048.CubicIndex

/-! Split the Burnside contribution by minimal support and then by
stable middle spaces containing that support. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r h : ℕ} {g : Changes d h}

theorem Base.rows_move_le (a : Base d e h) (g : Changes d h) :
    (g • a).rows ≤ movedSpace g.1 a.rows := by
  refine iSup_le fun f => ?_
  have hi : tensorIn (a.t (f.comp g.2.toLinearMap)) a.rows :=
    (tensor_in_iff _ _).mpr ⟨a.quad _,a.le_rows _⟩
  exact ((tensor_in_iff _ _).mp (tensorMove_inside g.1 hi)).2

theorem Base.rows_move (a : Base d e h) (g : Changes d h) :
    (g • a).rows = movedSpace g.1 a.rows := by
  refine le_antisymm (a.rows_move_le g) ?_
  have hh := (g • a).rows_move_le g⁻¹
  rw [inv_smul_smul] at hh
  have he : movedSpace g.1 a.rows ≤ movedSpace g.1 (movedSpace g.1⁻¹ (g • a).rows) :=
    Submodule.map_mono hh
  rwa [← movedSpace_mul,mul_inv_cancel,movedSpace_one] at he

abbrev FixedRoot (g : Changes d h) (r : ℕ) := {a : Root d r h // g • a.val = a.val}

abbrev FixedOver (a : FixedRoot g r) (e : ℕ) :=
  {E : Over a.val.val.E e // movedSpace g.1 E.val = E.val}

abbrev FixedRank (g : Changes d h) (e r : ℕ) :=
  {a : Stable g e // Module.finrank F a.val.rows = r}

def fixedRootOf (a : FixedRank g e r) : FixedRoot g r :=
  ⟨rootOf ⟨a.val.val,a.property⟩,by
    have ht := congrArg Base.t (show g • a.val.val = a.val.val from a.val.property)
    refine Base.ext ht ?_
    change movedSpace g.1 a.val.val.rows = a.val.val.rows
    rw [← Base.rows_move,show g • a.val.val = a.val.val from a.val.property]⟩

def expandFixed (a : FixedRoot g r) (E : FixedOver a e) : Stable g e :=
  ⟨expand a.val E.val,by
    have ht := congrArg Base.t a.property
    exact Base.ext ht E.property⟩

def splitFixed (g : Changes d h) (e r : ℕ) :
    FixedRank g e r ≃ Σ a : FixedRoot g r, FixedOver a e where
  toFun a := ⟨fixedRootOf a,⟨a.val.val.E,a.val.val.rows_le,a.val.val.dim⟩,
    congrArg Base.E a.val.property⟩
  invFun x := ⟨expandFixed x.1 x.2,by
    change Module.finrank F (expand x.1.val x.2.val).rows = r
    rw [expand_rows,x.1.val.val.dim]⟩
  left_inv a := Subtype.ext (Subtype.ext (Base.ext rfl rfl))
  right_inv := by
    rintro ⟨⟨⟨⟨t,E,hd,hi,hl,hj⟩,he⟩,hg⟩,W⟩
    change (⨆ f, tensorRows (t f)) = E at he
    subst E
    rfl

noncomputable def fixedTerm (a : Stable g e) : ℕ := a.val.rep.term (lift a)

noncomputable def extensions (a : FixedRoot g r) (e : ℕ) : ℕ :=
  ∑ᶠ E : FixedOver a e, fixedTerm (expandFixed a E)

theorem contribution_split (g : Changes d h) (e : ℕ) (hh : 2 ≤ h) :
    contribution e g = ∑ r ∈ Finset.Icc 2 e, ∑ᶠ a : FixedRoot g r, extensions a e := by
  classical
  let : Fintype (Stable g e) := Fintype.ofFinite _
  change (∑ a : Stable g e, fixedTerm a) = _
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 2 e)
    (g := fun a : Stable g e => Module.finrank F a.val.rows) (fun a _ =>
      Finset.mem_Icc.mpr ⟨a.val.rows_lower hh,
        (Submodule.finrank_mono a.val.rows_le).trans_eq a.val.dim⟩)]
  refine Finset.sum_congr rfl fun r _ => ?_
  let : Fintype (FixedRoot g r) := Fintype.ofFinite _
  let : ∀ a : FixedRoot g r, Fintype (FixedOver a e) := fun _ => Fintype.ofFinite _
  rw [Finset.sum_subtype (p := fun a : Stable g e => Module.finrank F a.val.rows = r)
    (Finset.univ.filter fun a : Stable g e =>
    Module.finrank F a.val.rows = r) (fun a => by simp) fixedTerm,
    ← (splitFixed g e r).symm.sum_comp (fun a => fixedTerm a.val),Fintype.sum_sigma]
  simp only [extensions,finsum_eq_sum_of_fintype]
  rfl

#print axioms contribution_split

end Gruppen2048.Binary.Third.Wide
