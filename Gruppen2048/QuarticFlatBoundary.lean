module

public import Gruppen2048.QuarticFlatResidual

/-! Detect a scalar coboundary by squares and the restriction to the middle subgroup. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

theorem zero_normal (n : ℕ) : Normal (fun (_ _ : Vec n) => 0) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem boundary_of_left (h : a.Law j)
    (hl : ∀ (r : Vec e) (x : a.Q), a.c x = 0 → j (firstFactor a.S r) x = 0)
    (hz : ∀ x, a.c x = 0 → j x x = 0) : a.Boundary j := by
  obtain ⟨f,hf,he,hd⟩ := residual h hl (kill_right h hl hz)
  obtain ⟨k,hk,hk'⟩ := hf.split (zero_normal d) (hd hz)
  refine ⟨fun x => k x.2,hk,fun x y hx hy => ?_⟩
  rw [he x y hx hy,coboundary]
  exact eq_sub_iff_add_eq.mpr ((hk' _ _).trans (add_zero _))

theorem coboundary_square (f : a.Q → F) (x : a.Q) :
    coboundary f x x = f (firstFactor a.S (quad a.S x.2)) := by
  rw [coboundary,tensor_add_self,← sq,twist_square,zero_sub]
  exact neg_eq_of_add_eq_zero_right (tensor_add_self _)

theorem boundary_iff (h : a.Law j) :
    a.Boundary j ↔ ∃ l : Vec e → F, a.SplitOn j l ∧
      ∀ x, a.c x = 0 → j x x = l (quad a.S x.2) := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨fun v => f (firstFactor a.S v),⟨hf,fun v w => ?_⟩,fun x hx => ?_⟩
    · dsimp only; rw [he _ _ (a.kills (a.first _)) (a.kills (a.first _)),coboundary,a.tap_add,
        sub_add_cancel]
    · rw [he _ _ hx hx,coboundary_square]
  rintro ⟨l,hl,he⟩
  let f := extend j l
  have hf : f 1 = 0 := (extend_middle h l 0).trans hl.1
  have hn := h.sub (law_coboundary hf)
  have h0 := boundary_of_left hn
    (fun r x hx => sub_eq_zero.mpr (extend_left h hl r x hx)) (fun x hx => by
      dsimp only [f]
      rw [he _ hx,coboundary_square,extend_middle h,sub_self])
  obtain ⟨k,hk,hk'⟩ := h0
  refine ⟨fun x => f x + k x,by dsimp only; rw [hf,hk,zero_add],fun x y hx hy => ?_⟩
  have hu := hk' x y hx hy
  simp only [coboundary] at hu ⊢
  linear_combination hu

theorem split_exists (h : a.Law j)
    (hm : ∀ v, j (firstFactor a.S v) (firstFactor a.S v) = 0) :
    ∃ l, a.SplitOn j l := by
  obtain ⟨l,h0,he⟩ := h.middle.split (zero_normal e) hm
  exact ⟨l,h0,fun v w => (he v w).trans (add_zero _)⟩

theorem split_unique {l l' : Vec e → F} (hl : a.SplitOn j l) (hl' : a.SplitOn j l') :
    ∃ L : Covec e, ∀ w, l' w = l w + L w := by
  have ha (v w) : l' (v+w) - l (v+w) = (l' v - l v) + (l' w - l w) := by
    linear_combination hl'.2 v w - hl.2 v w
  exact ⟨lineAdditive (fun v => l' v - l v) ha,fun w => by rw [lineAdditive_apply]; abel⟩

end Gruppen2048.Binary.Fourth.Flat.Base
