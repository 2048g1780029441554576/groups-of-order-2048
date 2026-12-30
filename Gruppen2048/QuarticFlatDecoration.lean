module

public import Gruppen2048.QuarticFlatOdd

/-! The extra quadratic refinement is one distinguished row of the middle space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third Third.Pairing

variable {d : ℕ} {a a' : Base d 3} {b : Pattern a} {b' : Pattern a'}
    {g : BasisChange d} {B : BasisChange 3}

theorem odd_pull (h : B b.r = b'.r) (w) : odd b'.r (B w) = odd b.r w := by
  simp only [odd,← h,EmbeddingLike.map_eq_zero_iff,B.injective.eq_iff]

theorem refine_add (b : Pattern a) (x y) :
    b.c (x+y) (x+y) + odd b.r (x+y) = (b.c x x + odd b.r x) + (b.c y y + odd b.r y) := by
  obtain ⟨j,hj⟩ := b.realize
  obtain ⟨X,Y,hp,hq⟩ := b.coordinates hj
  have hh := pair_middleSquare hj.1 x y
  rw [hj.2.1,hj.2.1,hj.2.1,hq] at hh
  rw [hh,hp,hp,hp,map_add,map_add,mask_add,add_add_add_comm _ _ (_ + _),
    tensor_add_self,add_zero,add_add_add_comm]

def refinement (b : Pattern a) : Covec 3 :=
  lineAdditive (fun w => b.c w w + odd b.r w) b.refine_add

def decoration (b : Pattern a) : Coeffs d := a.rowMap b.refinement

theorem refinement_axis (b : Pattern a) : b.refinement b.r = b.c b.r b.r := by
  simp [refinement,lineAdditive_apply,odd]

theorem decoration_mem (b : Pattern a) : b.decoration ∈ middleSpace a.S := by
  rw [← a.row_space]; exact ⟨_,rfl⟩

theorem decoration_lower (b : Pattern a) :
    b.decoration ∈ b.lower ↔ b.c b.r b.r = 0 := by
  rw [b.lower_mem,← b.refinement_axis]
  constructor
  · rintro ⟨l,hl,he⟩
    rwa [a.row_inj he] at hl
  intro h
  exact ⟨_,h,rfl⟩

theorem decoration_row (b : Pattern a) :
    b.decoration - b.row ∈ b.lower ↔ b.c b.r b.r = 1 := by
  change a.rowMap b.refinement - a.rowMap b.l ∈ b.lower ↔ _
  rw [← map_sub,b.lower_mem]
  have hs : (b.refinement - b.l) b.r = 0 ↔ b.c b.r b.r = 1 := by
    rw [LinearMap.sub_apply,b.refinement_axis,b.lr,sub_eq_zero]
  constructor
  · rintro ⟨l,hl,he⟩
    rw [a.row_inj he] at hl
    exact hs.mp hl
  exact fun h => ⟨_,hs.mpr h,rfl⟩

theorem Correspond.decoration (h : Correspond b b' g B) :
    changeCoeffs g 1 b.decoration = b'.decoration := by
  unfold Pattern.decoration
  rw [h.rowMap]
  apply congrArg a'.rowMap
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := B.surjective v
  change b.refinement (B.symm (B w)) = _
  rw [B.symm_apply_apply,refinement,refinement,lineAdditive_apply,lineAdditive_apply,
    h.square,odd_pull h.axis]

theorem square_of_decoration (h : ∀ x, B (quad a.S x) = quad a'.S (g x))
    (hr : B b.r = b'.r) (hd : changeCoeffs g 1 b.decoration = b'.decoration) :
    ∀ w, b'.c (B w) (B w) = b.c w w := by
  have hh : b'.refinement.comp B.toLinearMap = b.refinement := by
    apply tensor_quad_ext a.S
    intro x
    change b'.refinement (B (quad a.S x)) = _
    rw [h,← a'.row_eval,← a.row_eval,← decoration,← decoration,← hd]
    change toField (diag (changeColumns g 1 b.decoration) (g x)) = _
    rw [changeColumns_diag]; rfl
  intro w
  have ht := LinearMap.congr_fun hh w
  change b'.c (B w) (B w) + odd b'.r (B w) = b.c w w + odd b.r w at ht
  rw [odd_pull hr] at ht
  exact add_right_cancel ht

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
