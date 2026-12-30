module

public import Gruppen2048.QuarticFlatDescent
public import Gruppen2048.QuarticFlatExtract

/-! All flat labels reduce to scalar cocycles on the character kernel of a class-two group. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

variable {d e : ℕ}

structure Code (d e : ℕ) where
  a : Base d e
  j : a.Q → a.Q → F
  law : a.Law j
  strong : a.Strong j

namespace Code

noncomputable def recipe (x : Code d e) : x.a.Recipe :=
  ⟨⟨x.a.cosets.choose,x.a.cosets.choose_spec.1,x.a.cosets.choose_spec.2⟩,x.j,x.law⟩

abbrev GroupOf (x : Code d e) := x.recipe.Model

theorem realizes (x : Code d e) :
    ∃ p : Rows d e, Nonempty (x.GroupOf ≃* Label.GroupOf p.val) := by
  let b := x.recipe.projection
  have hs := b.shape x.recipe.reads.some x.strong
  obtain ⟨p,⟨i⟩⟩ := Label.complete hs
  exact ⟨⟨p,(rows_iff p).mpr (b.elementary.map i.symm)⟩,⟨i.symm⟩⟩

theorem complete (p : Rows d e) :
    ∃ x : Code d e, Nonempty (x.GroupOf ≃* Label.GroupOf p.val) := by
  obtain ⟨r,hr,ht⟩ := p.property
  let b := Bottom.projection' p.val hr ht
  obtain ⟨j,⟨l⟩⟩ := b.read
  let x : Code d e := ⟨Bottom.base p.val ht,j,l.law,Bottom.read_strong p.val hr ht l⟩
  exact ⟨x,⟨(Base.Reads.recover x.recipe l).some.symm⟩⟩

def Same (x y : Code d e) := Base.Related x.a y.a x.j y.j

theorem iso_iff (x y : Code d e) : Same x y ↔ Nonempty (x.GroupOf ≃* y.GroupOf) :=
  ⟨fun h => Base.Related.iso h x.recipe.reads.some y.recipe.reads.some,
    fun ⟨i⟩ => Base.related_of_iso x.recipe.reads.some y.recipe.reads.some x.strong y.strong i⟩

def rel (d e : ℕ) : Setoid (Code d e) where
  r := Same
  iseqv := {
    refl := fun _ => (iso_iff _ _).mpr ⟨MulEquiv.refl _⟩
    symm := fun h => (iso_iff _ _).mpr ⟨((iso_iff _ _).mp h).some.symm⟩
    trans := fun h k => (iso_iff _ _).mpr ⟨((iso_iff _ _).mp h).some.trans ((iso_iff _ _).mp k).some⟩ }

abbrev Classes (d e : ℕ) := Quotient (rel d e)

theorem bridge (d e : ℕ) : Nat.card (Types d e) = Nat.card (Classes d e) := by
  choose p hp using fun x : Code d e => x.realizes
  have key (x y : Code d e) : rel d e x y ↔ Flat.rel d e (p x) (p y) := by
    change Same x y ↔ Label.Related (p x).val (p y).val
    rw [iso_iff,← Label.iso_iff]
    exact ⟨fun ⟨j⟩ => ⟨((hp x).some.symm.trans j).trans (hp y).some⟩,
      fun ⟨j⟩ => ⟨((hp x).some.trans j).trans (hp y).some.symm⟩⟩
  let f : Classes d e → Types d e := Quotient.map p fun x y h => (key x y).mp h
  have inj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v h
    exact Quotient.sound ((key u v).mpr (Quotient.exact h))
  have onto : Function.Surjective f := by
    intro x
    refine Quotient.inductionOn x ?_
    intro q
    obtain ⟨u,⟨j⟩⟩ := complete q
    refine ⟨Quotient.mk _ u,Quotient.sound ?_⟩
    change Label.Related (p u).val q.val
    exact (Label.iso_iff _ _).mp ⟨(hp u).some.symm.trans j⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm

theorem target (hs : d+e+1+1 = 11) (hd : 0 < d) (he : 0 < e) :
    Nat.card (Target d e) = Nat.card (Classes d e) :=
  (count hs hd he).trans (bridge d e)

end Gruppen2048.Binary.Fourth.Flat.Code
