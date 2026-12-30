module

public import Gruppen2048.FlatFibre
public import Gruppen2048.QuarticGraded

/-! Eine vollständige, getrennte Liste von Typen, rekursiv ab den
vier Schichten. In jeder Stufe wird nur innerhalb eines Elternteils
nach der Wirkung auf der affinen Faser identifiziert. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC Binary Fourth

noncomputable section

structure Catalog (d e h : ℕ) where
  I : Type
  [finite : Finite I]
  entry : I → Parent d e h
  apart : ∀ i j, Nonempty ((entry i).H ≃* (entry j).H) → i = j
  complete : ∀ (G : Type) [Group G] [Finite G], Shape G d e h →
    ∃ i, Nonempty ((entry i).H ≃* G)

attribute [instance] Catalog.finite

namespace Catalog

variable {d e h : ℕ}

abbrev Roots (d e : ℕ) :=
  {x : Label.Types d e 1 1 // Skip (Label.GroupOf x.out) 2}

def root (x : Roots d e) : Parent d e 0 where
  H := Label.GroupOf x.val.out
  shape := ⟨Label.shape _,x.property⟩

def base (d e : ℕ) : Catalog d e 0 where
  I := Roots d e
  finite := by
    have := Label.finite (d := d) (e := e) (h := 1) (k := 1)
    infer_instance
  entry := root
  apart := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨i⟩
    have hh : Quotient.mk (Label.rel d e 1 1) x.out = Quotient.mk _ y.out :=
      Quotient.sound ((Label.iso_iff _ _).mp ⟨i⟩)
    rw [Quotient.out_eq,Quotient.out_eq] at hh
    exact Subtype.ext hh
  complete := by
    intro G _ _ hg
    obtain ⟨p,⟨i⟩⟩ := Label.complete (d := d) (e := e) (h := 1) (k := 1) hg.size
    let x := Quotient.mk (Label.rel d e 1 1) p
    have hr : Label.Related x.out p := Quotient.exact (Quotient.out_eq x)
    let j := ((Label.iso_iff _ _).mpr hr).some.trans i
    exact ⟨⟨x,(hg.iso j.symm).skip⟩,⟨j⟩⟩

variable (c : Catalog d e h)

def next : Catalog d e (h+1) where
  I := Σ i : c.I, (c.entry i).Branch
  entry x := (c.entry x.1).child x.2
  apart := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨a⟩
    have b := QuotientGroup.congr _ _ a (series_iso a (h+4))
    have h := c.apart i j ⟨(((c.entry i).base x).some.symm.trans b).trans
      ((c.entry j).base y).some⟩
    subst j
    have he := (c.entry i).apart (x := x) (y := y) a
    subst y
    rfl
  complete := by
    intro G _ _ hg
    obtain ⟨i,⟨a⟩⟩ := c.complete _ hg.parent
    obtain ⟨x,hx⟩ := (c.entry i).complete hg a
    exact ⟨⟨i,x⟩,hx⟩

theorem next_card [Fintype c.I] :
    Nat.card c.next.I = ∑ i : c.I, Nat.card (c.entry i).Branch := by
  let (i : c.I) := Fintype.ofFinite (c.entry i).Branch
  change Nat.card (Σ i : c.I, (c.entry i).Branch) = _
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

end Catalog

def catalog (d e : ℕ) : (h : ℕ) → Catalog d e h
  | 0 => Catalog.base d e
  | h+1 => (catalog d e h).next

abbrev Labels (d e h : ℕ) := (catalog d e h).I

theorem model_iff {d e h : ℕ} {G : Type} [Group G] [Finite G] :
    Shape G d e h ↔ ∃ i : Labels d e h, Nonempty (((catalog d e h).entry i).H ≃* G) :=
  ⟨(catalog d e h).complete G,fun ⟨i,⟨a⟩⟩ => ((catalog d e h).entry i).shape.iso a⟩

theorem iso_iff {d e h : ℕ} (i j : Labels d e h) :
    Nonempty (((catalog d e h).entry i).H ≃* ((catalog d e h).entry j).H) ↔ i = j :=
  ⟨(catalog d e h).apart _ _,by rintro rfl; exact ⟨MulEquiv.refl _⟩⟩

end
end Gruppen2048.Flat
