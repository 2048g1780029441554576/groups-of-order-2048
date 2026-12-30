module

public import Gruppen2048.QuarticFlatPreserve

/-! Every stable pattern in middle dimension three has a fixed sheet. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {g : BasisChange d}
    {B : BasisChange e} {j : a.Q → a.Q → F}

theorem diagonal_boundary (b : Pattern a) (h : a.Law j)
    (hz : ∀ x, a.c x = 0 → j x x = 0) : a.Boundary j := by
  obtain ⟨l,hl⟩ := split_exists h (fun v => hz _ (a.kills (a.first v)))
  let m := fun v => l v + b.l v * l b.r
  have hm : a.SplitOn j m := by
    refine ⟨by simp [m,hl.1],fun v w => ?_⟩
    dsimp only [m]
    rw [map_add,add_mul,← add_assoc,hl.2,add_add_add_comm]
  refine (boundary_iff h).mpr ⟨m,hm,fun x hx => ?_⟩
  rw [hz _ hx]
  rcases b.axis x.2 hx with he|he
  · rw [he,hm.1]
  rw [he]
  dsimp only [m]
  rw [b.lr,one_mul,tensor_add_self]

theorem fixed_of_preserved (hj : b.Realizes j) {P : a.Q ≃* a.Q} (hp : Above P g)
    (hc : ∀ x, a.c (P x) = a.c x)
    (he : ∀ x, a.c x = 0 → j (P x) (P x) = j x x) :
    Nonempty (b.Fixed g) := by
  let X : Code d e := ⟨a,j,hj.1,hj.strong⟩
  have hl : a.Law (Code.difference X X P) := Code.diff_law (x := X) (y := X) (P := P) hc
  have hb := b.diagonal_boundary hl (fun x hx => sub_eq_zero.mpr (he x hx).symm)
  exact ⟨⟨⟨X.sheet,j,hj,rfl⟩,(Code.fixed_iff X g).mpr (Code.compare_iff.mpr ⟨P,hp,hc,hb⟩)⟩⟩

theorem Stable.exists_fixed (s : b.Stable g B) (he : e = 3) : Nonempty (b.Fixed g) := by
  obtain ⟨L,hl,hi⟩ := s.adapt
  obtain ⟨R⟩ := s.root hl
  obtain ⟨o⟩ := R.origin hl
  obtain ⟨P,hp,hc,_,hh⟩ := o.preserve he s hl hi
  exact fixed_of_preserved o.good hp hc hh

theorem Stable.count (s : b.Stable g B) (he : e = 3) :
    Nat.card (b.Fixed g) = b.weight g :=
  b.fixed_card g he (s.exists_fixed he)

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
