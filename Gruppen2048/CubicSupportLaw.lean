module

public import Gruppen2048.CubicFiber
public import Gruppen2048.CubicAffine
public import Gruppen2048.CubicAddLinear
public import Gruppen2048.CubicMovedSpace

/-! Quadrattafeln der Gruppen über einer mittleren Schicht. Zwei Identitäten
bestimmen die Diagonale eines Kozykels bis auf quadratische Abbildungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}

theorem cross_add_right (s : Family d e) (x y z : Vec d) :
    cross s x (y+z) = cross s x y + cross s x z := by
  simp only [cross,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]

theorem cross_add_left (s : Family d e) (x y z : Vec d) :
    cross s (x+y) z = cross s x z + cross s y z := by
  simp only [cross,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]

section Law

variable (u : L.Law B t) (hu : Over u s)

include u hu

theorem law_eq (x y z : Vec d) :
    t (x+y) z = t x (y+z) + t y z + L.inc (B x (cross s y z)) - t x y := by
  have hh := u.cocycle x y z
  rw [hu] at hh
  rw [← hh]
  abel

theorem square_add (x y : Vec d) :
    t (x+y) (x+y) = t x x + t y y - (t x y + t y x) +
      L.inc (B (x+y) (cross s y x) + B x (cross s y y)) := by
  have h1 := law_eq u hu y y x
  rw [twice,u.left] at h1
  have h2 : t y (x+y) = t y y - t y x - L.inc (B y (cross s y x)) := by
    rw [add_comm x y]
    rw [eq_comm,sub_eq_zero] at h1
    rw [← sub_eq_zero,← sub_eq_zero.mpr h1]
    abel
  have h3 := law_eq u hu x y (x+y)
  rw [show y+(x+y) = x by rw [add_left_comm,twice,add_zero],h2,cross_add_right] at h3
  rw [h3]
  simp only [map_add,LinearMap.add_apply,sub_eq_add_neg,L.neg_inc,neg_add]
  abel

theorem swap_add (x y z : Vec d) :
    t (x+y) z + t z (x+y) = (t x z + t z x) + (t y z + t z y) +
      L.inc (B x (cross s y z + cross s z y) + B z (cross s x y)) := by
  have h1 := law_eq u hu x y z
  have h2 := law_eq u hu z x y
  have h3 := law_eq u hu x z y
  have h4 : t z (x+y) = t (x+z) y + t z x - t x y - L.inc (B z (cross s x y)) := by
    rw [add_comm x z,h2]; abel
  rw [h1,h4,h3]
  have hd (p q : Vec d) : t p q + t p q = L.inc (L.square (cross s p q)) := by
    rw [← hu,L.dbl]
  have hz : (t x (y+z) + t x (y+z)) - (t x y + t x y) - (t x z + t x z) = 0 := by
    rw [hd,hd,hd,cross_add_right,map_add,map_add]
    abel
  rw [add_comm z y,← sub_eq_zero]
  simp only [map_add,sub_eq_add_neg,L.neg_inc,neg_add] at hz ⊢
  have h5 := L.inc_twice (B x (cross s y z))
  have h6 := L.inc_twice (B x (cross s z y))
  have h7 := L.inc_twice (B z (cross s x y))
  have h8 := congrArg₂ (· + ·) (congrArg₂ (· + ·) hz h5) (congrArg₂ (· + ·) h6 h7)
  simp only [add_zero] at h8
  rw [← h8]
  abel

end Law

/-- Der aus einer Quadrattafel berechnete symmetrische Anteil. -/
def swapOf (L : Layers M e h) (s : Family d e) (B : ActionData d e h) (r : Vec d → M)
    (x y : Vec d) : M :=
  r x + r y - r (x+y) + L.inc (B (x+y) (cross s y x) + B x (cross s y y))

structure Squares (L : Layers M e h) (s : Family d e) (B : ActionData d e h)
    (r : Vec d → M) : Prop where
  zero : r 0 = 0
  proj : ∀ x, L.proj (r x) = cross s x x
  add : ∀ x y z, swapOf L s B r (x+y) z = swapOf L s B r x z + swapOf L s B r y z +
    L.inc (B x (cross s y z + cross s z y) + B z (cross s x y))

theorem law_squares (u : L.Law B t) (hu : Over u s) : Squares L s B (fun x => t x x) := by
  have he (x y : Vec d) : swapOf L s B (fun x => t x x) x y = t x y + t y x := by
    rw [swapOf,square_add u hu,← sub_eq_zero]
    simp only [sub_eq_add_neg,L.neg_inc,neg_add,neg_neg]
    abel_nf
    rw [two_zsmul,L.inc_twice]
  refine ⟨u.left 0,fun x => hu x x,fun x y z => ?_⟩
  rw [he,he,he,swap_add u hu]

theorem squares_param (u : L.Law B t) (hu : Over u s) {r : Vec d → M}
    (hr : Squares L s B r) : ∃ a : Pair d → Vec h, ∀ x, r x = t x x + L.inc (diag a x) := by
  have hex (x : Vec d) : ∃ z, L.inc z = r x - t x x := by
    apply (L.exact _).mp
    rw [map_sub,hr.proj,hu,sub_self]
  choose D hD using hex
  have ht := law_squares u hu
  have h0 : D 0 = 0 := by
    apply L.inj
    rw [hD,hr.zero,u.left,sub_zero,map_zero]
  have hp (x y : Vec d) : L.inc (pol D x y) =
      swapOf L s B (fun x => t x x) x y - swapOf L s B r x y := by
    change L.inc (D (x+y) - D x - D y) = _
    rw [map_sub,map_sub,hD,hD,hD]
    simp only [swapOf]
    abel
  have ha (x y z : Vec d) : pol D (x+y) z = pol D x z + pol D y z := by
    apply L.inj
    rw [map_add,hp,hp,hp,hr.add,ht.add]
    abel
  have hb : diag (columns D) = D := reconstruct D h0 ha
  refine ⟨columns D,fun x => ?_⟩
  rw [hb,hD]
  abel

/-- Zu jeder zulässigen Quadrattafel gibt es einen Kozykel. -/
theorem squares_law (hc : Compatible s L.square B) {r : Vec d → M} (hr : Squares L s B r) :
    ∃ t, ∃ u : L.Law B t, Over u s ∧ ∀ x, t x x = r x := by
  obtain ⟨t,u,hu⟩ := (over_iff L s B).mpr hc
  obtain ⟨a,ha⟩ := squares_param u hu hr
  exact ⟨_,shifted_law u a,shifted_over hu a,fun x => (ha x).symm⟩

/-- Basiswechsel, die zu einem Automorphismus der Gruppe gehören. -/
def fixer (u : L.Law B t) (s : Family d e) : Subgroup (First d) where
  carrier := {P | ∃ Q Z f l, Witness u u s s P Q Z f l}
  one_mem' := ⟨_,_,_,_,Witness.refl _ _⟩
  mul_mem' := by
    rintro _ _ ⟨_,_,_,_,hp⟩ ⟨_,_,_,_,hq⟩
    exact ⟨_,_,_,_,hq.trans hp⟩
  inv_mem' := by
    rintro _ ⟨_,_,_,_,hp⟩
    exact ⟨_,_,_,_,hp.symm⟩

#print axioms squares_law

end Gruppen2048.Binary.Third.Support
