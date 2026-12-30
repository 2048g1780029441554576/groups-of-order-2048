module

public import Gruppen2048.QuarticFlatStrata
public import Gruppen2048.CubicFoldFlatMove

/-! Stability of the middle quadratic form and the radical label under a prescribed lift. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {g : BasisChange d}
    {B : BasisChange e}

structure Stable (b : Pattern a) (g : BasisChange d) (B : BasisChange e) : Prop where
  char : ∀ x, a.C (g x) = a.C x
  preserves : ∀ x, B (quad a.S x) = quad a.S (g x)
  axis : B b.r = b.r
  square : ∀ w, b.c (B w) (B w) = b.c w w
  mark : ∀ v, a.C v = 0 → b.n (g v) = b.n v

theorem Stable.row (s : b.Stable g B) (v) (hv : a.C v = 0) :
    quad a.S (g v) = quad a.S v := by
  rw [← s.preserves]
  rcases b.axis v hv with h|h
  · rw [h,map_zero]
  rw [h,s.axis]

theorem Stable.invariant (s : b.Stable g B) (hs : b.c b.r b.r = 1) :
    ∃ L : Covec e, L b.r = 1 ∧ ∀ w, L (B w) = L w := by
  have hn : b.r ∉ LinearMap.range (B.toLinearMap - LinearMap.id) := by
    rintro ⟨v,hv⟩
    change B v - v = b.r at hv
    have hh := s.square v
    rw [sub_eq_iff_eq_add.mp hv,b.normal.diagonal,b.radical v,tensor_add_self,
      add_zero,hs] at hh
    exact one_ne_zero (add_right_cancel (hh.trans (zero_add _).symm))
  obtain ⟨L,hL,hr⟩ := Pairing.Fold.Flat.exists_separating hn
  exact ⟨L,hr,fun w => sub_eq_zero.mp ((map_sub L _ _).symm.trans
    (hL _ (LinearMap.mem_range_self _ w)))⟩

theorem replace_allowed (b : Pattern a) {l : Covec e} (hl : l b.r = 1) :
    a.Allowed l (b.c b.r b.r) b.n := by
  have he (v) (hv : a.C v = 0) : l (quad a.S v) = b.l (quad a.S v) := by
    rcases b.axis v hv with h|h
    · rw [h,map_zero,map_zero]
    rw [h,hl,b.lr]
  rcases b.allowed with ⟨hs,h|h⟩|⟨hs,m,h⟩
  · exact Or.inl ⟨hs,Or.inl h⟩
  · exact Or.inl ⟨hs,Or.inr fun v hv => (he v hv).trans (h v hv)⟩
  exact Or.inr ⟨hs,m,fun v hv => (he v hv).trans (h v hv)⟩

theorem Stable.adapt (s : b.Stable g B) :
    ∃ L : Covec e, L b.r = 1 ∧ (b.c b.r b.r = 1 → ∀ w, L (B w) = L w) := by
  rcases scalar_cases (b.c b.r b.r) with h|h
  · exact ⟨b.l,b.lr,fun ht => (zero_ne_one (h.symm.trans ht)).elim⟩
  obtain ⟨L,hr,he⟩ := s.invariant h
  exact ⟨L,hr,fun _ => he⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
