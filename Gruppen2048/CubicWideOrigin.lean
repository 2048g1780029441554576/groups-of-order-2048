module

public import Gruppen2048.CubicWideLaw
public import Gruppen2048.CubicWideEval

/-! A common affine fixed point for every height when the cross term
has a common first linear factor. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Shared

open Layers Layers.Model Pairing

variable {d e h m : ℕ} {A : Datum d e h} (R : Shared A.s)

include R

theorem common_fixed (he : 2 ≤ e) : ∃ x : A.space, ∀ g : A.stabilizer, g • x = x := by
  obtain ⟨C,hd,hc⟩ := R.form_exists
  obtain ⟨D⟩ := chart_exists hd
  have ho : Over (R.law D hc) A.s := R.project_factor D
  obtain ⟨a,ha,_⟩ := diagonal_param A.over_base ho
  refine ⟨A.point a,?_⟩
  rintro ⟨⟨P,Q,Z⟩,hp⟩
  change A.Admits A (P,Q,Z) at hp
  have hq : ∀ x, Q (quad A.s x) = quad A.s (P x) := hp.quad_eq
  have hs : ∀ v, Z (A.S v) = A.S (Q v) := hp.square_eq
  have hb : ∀ x v, Z (A.B x v) = A.B (P x) (Q v) := hp.action_eq
  have hC (v w : Vec e) : Z (C v w) = C (Q v) (Q w) := by
    obtain ⟨x,rfl⟩ := R.onto v
    rw [R.vector_eq he P Q hq,hc,hc,adjusted_apply,adjusted_apply,map_add,map_smul,hb,hs,
      R.scalar_eq he P Q hq]
  obtain ⟨f,hi,hp',hf⟩ := D.transport Q Z hs hC
  apply (A.smul_iff _ _ _).mpr
  refine ⟨f,0,⟨⟨hq,hs,hb⟩,hi,hp',rfl,?_,?_⟩⟩
  · intro x y
    change Q (cross A.s x y) + 0 = 0 + 0 + cross A.s (P x) (P y)
    rw [R.eq,R.eq,map_smul,R.scalar_eq he P Q hq,R.vector_eq he P Q hq,add_zero,zero_add,zero_add]
  · intro x
    change f (A.kernel.shifted A.start a x x) =
      A.kernel.inc (A.kernel.square 0 + A.B (P x) 0) + A.kernel.shifted A.start a (P x) (P x)
    rw [map_zero,map_zero,add_zero,map_zero,zero_add,shifted_diag,shifted_diag,← ha,← ha,
      R.factor_diagonal,R.factor_diagonal,R.scalar_eq he P Q hq,← R.vector_eq he P Q hq]
    split <;> first | exact hf _ | exact map_zero f

theorem term_eq (he : 2 ≤ e) (g : A.stabilizer) {ps : Places} {rs ss gs zs : List ℕ}
    {bs : List (List ℕ)} (hp : GoodPlaces d m ps) (hr : SolveRows hp A.s rs)
    (hs : SolutionColumns A ss bs) (hg : DualColumns g.val.1 gs) (hz : Encodes g.val.2.2 zs) :
    A.term g = linearValue (h*m) (systemWords d e h m ps rs ss bs gs zs) := by
  obtain ⟨x,hx⟩ := R.common_fixed he
  exact term_words_fixed g hp hr hs hg hz ⟨x,hx g⟩

#print axioms common_fixed
#print axioms term_eq

end Gruppen2048.Binary.Third.Wide.Shared
