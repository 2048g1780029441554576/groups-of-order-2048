module

public import Gruppen2048.CubicWideRestriction
public import Gruppen2048.CubicWideRank

/-! Pull back a law over the minimal middle space. Projection to its
old kernel and to the new middle coordinates determines every element. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Restriction

open Layers Layers.Model

variable {d e r h : ℕ} {A : Datum d r h} {D : Datum d e h}
variable (R : Restriction A D)

def pull : AddSubgroup (Vec e × Carrier A.S) where
  carrier := {u | R.L u.1 = A.kernel.proj u.2}
  zero_mem' := (map_zero R.L).trans (map_zero A.kernel.proj).symm
  add_mem' {x y} hx hy := (map_add R.L x.1 y.1).trans
    ((congrArg₂ (· + ·) hx hy).trans (map_add A.kernel.proj x.2 y.2).symm)
  neg_mem' {x} hx := (map_neg R.L x.1).trans
    ((congrArg Neg.neg hx).trans (map_neg A.kernel.proj x.2).symm)

def layers : Layers R.pull e h where
  inc := {
    toFun := fun z => ⟨(0,A.kernel.inc z),(map_zero R.L).trans (A.kernel.proj_inc z).symm⟩
    map_zero' := Subtype.ext (Prod.ext rfl (map_zero A.kernel.inc))
    map_add' := fun x y => Subtype.ext (Prod.ext (zero_add _).symm (map_add A.kernel.inc x y)) }
  proj := {
    toFun := fun u => u.val.1
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  inj := fun _ _ he => A.kernel.inj (congrArg (fun u : R.pull => u.val.2) he)
  surj := by
    intro w
    obtain ⟨b,hb⟩ := A.kernel.surj (R.L w)
    exact ⟨⟨(w,b),hb.symm⟩,rfl⟩
  exact := by
    intro u
    change u.val.1 = 0 ↔ _
    constructor
    · intro hu
      have hp : A.kernel.proj u.val.2 = 0 :=
        (show R.L u.val.1 = A.kernel.proj u.val.2 from u.property).symm.trans
          ((congrArg R.L hu).trans (map_zero R.L))
      obtain ⟨z,hz⟩ := (A.kernel.exact _).mp hp
      exact ⟨z,Subtype.ext (Prod.ext hu.symm hz)⟩
    · rintro ⟨z,rfl⟩
      rfl
  square := D.S
  dbl := by
    intro u
    refine Subtype.ext (Prod.ext (twice u.val.1).symm ?_)
    change A.kernel.inc (D.S u.val.1) = u.val.2 + u.val.2
    rw [R.square_eq,show R.L u.val.1 = A.kernel.proj u.val.2 from u.property]
    exact A.kernel.dbl _

variable {t : Vec d → Vec d → Carrier A.S} {u : A.kernel.Law A.B t}

def cocycle (hu : Layers.Over u A.s) (x y : Vec d) : R.pull :=
  ⟨(cross D.s x y,t x y),(R.cross_eq x y).trans (hu x y).symm⟩

theorem law (hu : Layers.Over u A.s) : R.layers.Law D.B (R.cocycle hu) := by
  constructor
  · intro x y z
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change cross D.s x y + cross D.s (x+y) z - cross D.s x (y+z) - cross D.s y z = 0
      rw [cross_split_left,cross_split_right]
      abel
    · change t x y + t (x+y) z - t x (y+z) - t y z =
        A.kernel.inc (D.B x (cross D.s y z))
      rw [u.cocycle,hu,R.action_eq,R.cross_eq]
  · intro x
    exact Subtype.ext (Prod.ext (show cross D.s 0 x = 0 by simp [cross]) (u.left x))
  · intro x
    exact Subtype.ext (Prod.ext (show cross D.s x 0 = 0 by simp [cross]) (u.right x))

theorem over (hu : Layers.Over u A.s) : Layers.Over (R.law hu) D.s := fun _ _ => rfl

theorem standardize (hu : Layers.Over u A.s) :
    ∃ a : Forms d h, ∃ f l, Witness (R.law hu) (D.law a) D.s D.s
      (LinearEquiv.refl F _) (LinearEquiv.refl F _) (LinearEquiv.refl F _) f l := by
  have hg : Graded (R.law hu) D.base D.s D.s
      (LinearEquiv.refl F _) (LinearEquiv.refl F _) (LinearEquiv.refl F _) :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨f,l,c⟩ := hg.comparison
  obtain ⟨a,ha,_⟩ := c.offset (R.over hu) D.over_base
  refine ⟨a,f,l,⟨⟨hg.quad_eq,hg.square_eq,hg.action_eq⟩,c.inc_eq,c.proj_eq,c.zero,c.cross_eq,?_⟩⟩
  intro x
  rw [ha,shifted_diag]
  simp only [LinearEquiv.refl_apply]
  abel

#print axioms standardize

end Gruppen2048.Binary.Third.Wide.Restriction
