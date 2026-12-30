module

public import Gruppen2048.LayerZTest

/-! Die letzte Familie von Scherspalten liegt geometrisch in den
Fasern der Projektion auf obere Translationsklassen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r)

def moveLower (x : Lower r) (p : Params d e h k) : Lower r :=
  x + ⟨shearMatrix r p,shear_valid r p⟩

theorem moveLower_add (x : Lower r) (p q : Params d e h k) :
    moveLower x (p+q) = moveLower (moveLower x p) q := by
  apply Subtype.ext
  change x.val + shearMatrix r (p+q) = x.val + shearMatrix r p + shearMatrix r q
  rw [map_add,add_assoc]

theorem moveLower_last (x : Lower r) (a : Vec h →ₗ[F] Vec k) :
    (moveLower x (0,0,a)).val =
      (x.val.1,x.val.2.1 + a.comp A.S,x.val.2.2 + lastAction A a) := by
  change x.val + shearMatrix r (0,0,a) = _
  rw [last_column]
  exact Prod.ext (add_zero _) rfl

theorem last_cell (x : Lower r) (a : Vec h →ₗ[F] Vec k) :
    o.cell (moveLower x (0,0,a)) = o.cell x := by
  have hh := (moveLower x (0,0,a)).property
  rw [moveLower_last] at hh
  have he : moveLower x (0,0,a) = ⟨_,hh⟩ := Subtype.ext (moveLower_last _ _)
  rw [he]
  obtain ⟨p,hp⟩ := o.shift_class (S := x.val.2.1) (B := x.val.2.2) a x.val.1 hh x.property
  exact o.cell_eq hp

theorem last_periods (x : Lower r) (a : Vec h →ₗ[F] Vec k) :
    o.periods (moveLower x (0,0,a)) = o.periods x := by
  let y := moveLower x (0,0,a)
  have he : o.classOf (y,0) ∈ o.cell x := by
    rw [← o.last_cell x a]
    exact ⟨0,rfl⟩
  obtain ⟨p,hp⟩ := he
  apply Submodule.ext
  intro l
  have ht := o.translate hp l
  rw [zero_add] at ht
  change l ∈ o.periods y ↔ _
  rw [o.mem_periods,← ht,← hp,o.class_eq,add_sub_cancel_left]

#print axioms last_cell
#print axioms last_periods

end Gruppen2048.Binary.Fourth.Layer.Start
