module

public import Gruppen2048.QuarticFlatPlane

/-! Stable linear factors and the remaining row modulo the product plane. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third Third.Pairing

variable {d e : ℕ} {a a' : Base d e} {b : Pattern a} {b' : Pattern a'}
    {g : BasisChange d} {B : BasisChange e}

theorem Stable.correspond (s : b.Stable g B) : Correspond b b g B :=
  ⟨s.char,s.preserves,s.axis,s.square,s.mark⟩

theorem Correspond.character (h : Correspond b b' g B) : pullForm g a.C = a'.C := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := g.surjective v
  rw [h.char]
  exact congrArg a.C (g.symm_apply_apply _)

theorem Correspond.rowMap (h : Correspond b b' g B) (l : Covec e) :
    changeCoeffs g 1 (a.rowMap l) = a'.rowMap (pullForm B l) := by
  apply Scalar.ext
  intro v
  obtain ⟨x,rfl⟩ := g.surjective v
  change toField (diag (changeColumns g 1 _) (g x)) = _
  rw [changeColumns_diag,a'.row_eval,← h.preserves]
  exact (a.row_eval l x).trans (congrArg l (B.symm_apply_apply _)).symm

theorem Correspond.on_axis (h : Correspond b b' g B) (l : Covec e) :
    pullForm B l b'.r = l b.r := by
  rw [← h.axis]
  exact congrArg l (B.symm_apply_apply _)

theorem Correspond.lower (h : Correspond b b' g B) {q} (hq : q ∈ b.lower) :
    changeCoeffs g 1 q ∈ b'.lower := by
  obtain ⟨l,hl,rfl⟩ := (b.lower_mem _).mp hq
  exact (b'.lower_mem _).mpr ⟨_,(h.on_axis l).trans hl,(h.rowMap l).symm⟩

theorem Correspond.plane (h : Correspond b b' g B) {l} (hl : l ∈ b.plane) :
    pullForm g l ∈ b'.plane := by
  have hh := h.lower (q := pureLinear a.C l) hl
  change changeColumns g 1 (productCol a.C l) ∈ b'.lower at hh
  rw [change_productCol,h.character] at hh
  exact hh

theorem Correspond.row (h : Correspond b b' g B) :
    changeCoeffs g 1 b.row - b'.row ∈ b'.lower := by
  change changeCoeffs g 1 (a.rowMap b.l) - a'.rowMap b'.l ∈ b'.lower
  rw [h.rowMap,← map_sub]
  exact (b'.lower_mem _).mpr ⟨_,by rw [LinearMap.sub_apply,h.on_axis,b.lr,b'.lr,sub_self],rfl⟩

theorem Correspond.flag (h : Correspond b b' g B) : b.c b.r b.r = b'.c b'.r b'.r :=
  (h.square b.r).symm.trans (by rw [h.axis])

theorem restriction_eq (a : Base d e) (l m : Covec d) :
    (∀ v, a.C v = 0 → l v = m v) ↔ l = m ∨ l = m + a.C := by
  constructor
  · intro h
    obtain ⟨w,_,hw⟩ := a.cosets
    let x := (w 1).2
    have hx : a.C x = 1 := hw 1
    have hu (v) : l v = m v + a.C v * (m x - l x) := by
      have hh := h (v + a.C v • x)
        (by rw [map_add,map_smul,hx,smul_eq_mul,mul_one,tensor_add_self])
      rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
      linear_combination hh
    rcases scalar_cases (m x - l x) with he|he
    · exact Or.inl (LinearMap.ext fun v => by rw [hu,he,mul_zero,add_zero])
    exact Or.inr (LinearMap.ext fun v => by rw [hu,he,mul_one,LinearMap.add_apply])
  rintro (rfl|rfl) v hv
  · rfl
  rw [LinearMap.add_apply,hv,add_zero]

theorem Correspond.mark_class (h : Correspond b b' g B) :
    pullForm g b.n = b'.n ∨ pullForm g b.n = b'.n + a'.C := by
  apply (restriction_eq a' _ _).mp
  intro v hv
  obtain ⟨x,rfl⟩ := g.surjective v
  rw [h.char] at hv
  rw [h.mark _ hv]
  exact congrArg b.n (g.symm_apply_apply _)

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
