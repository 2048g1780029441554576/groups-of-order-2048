module

public import Gruppen2048.Frame
public import Gruppen2048.Series

/-! Die Daten einer zentralen Erweiterung mit zyklischer Frattinigruppe. -/

@[expose] public section

namespace Gruppen2048.Binary

open scoped commutatorElement

structure Marked (d : ℕ) where
  l : Vec d →ₗ[F] F
  ne : l ≠ 0
  b : Vec d → Vec d → F
  add : ∀ x y z, b (x+y) z = b x z + b y z
  symm : ∀ x y, b x y = b y x
  alt : ∀ x, b x x = 0

def markedRel (d : ℕ) : Setoid (Marked d) where
  r p q := ∃ g : BasisChange d, (∀ x, p.l x = q.l (g x)) ∧ ∀ x y, p.b x y = q.b (g x) (g y)
  iseqv := {
    refl := fun _ => ⟨LinearEquiv.refl _ _, fun _ => rfl, fun _ _ => rfl⟩
    symm := by
      rintro p q ⟨g,hl,hb⟩
      exact ⟨g.symm, fun x => by rw [hl, g.apply_symm_apply],
        fun x y => by rw [hb, g.apply_symm_apply, g.apply_symm_apply]⟩
    trans := by
      rintro p q r ⟨g,hl,hb⟩ ⟨j,ml,mb⟩
      exact ⟨g.trans j,fun x => (hl x).trans (ml _),
        fun x y => (hb x y).trans (mb _ _)⟩
  }

abbrev MarkedTypes (d : ℕ) := Quotient (markedRel d)

structure HasMarked {d : ℕ} {G : Type} [Group G] (p : Marked d) (h : ℕ)
    (t : G) (π : G →* Multiplicative (Vec d)) : Prop where
  onto : Function.Surjective π
  ker : π.ker = Subgroup.zpowers t
  order : orderOf t = 2 ^ h
  central : t ∈ Subgroup.center G
  squares : ∀ x : G, ∃ i : ℕ, x ^ 2 = t ^ (2*i + (p.l (π x).toAdd).val)
  bracket : ∀ x y : G, ⁅x,y⁆ = (t ^ (2 ^ (h-1) : ℕ)) ^ (p.b (π x).toAdd (π y).toAdd).val

end Gruppen2048.Binary
