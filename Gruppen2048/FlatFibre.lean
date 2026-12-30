module

public import Gruppen2048.FlatTest

/-! Die Faser zu einem festen Elternteil. Der einzige inhomogene Test
ist die Diagonale an einem Element der vorletzten Schicht. Ein Wechsel
ist ein Elternautomorphismus mit einer Kokette. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC Binary FactorModel Fourth

noncomputable section

structure Parent (d e h : ℕ) where
  H : Type
  [group : Group H]
  [finite : Finite H]
  shape : Shape H d e h

attribute [instance] Parent.group Parent.finite

namespace Parent

variable {d e h : ℕ} (p : Parent d e h)

def probe := Classical.choose p.shape.test

theorem probe_spec : Test p.H h p.probe := Classical.choose_spec p.shape.test

abbrev Fibre := {f : p.H → p.H → V 1 // IsNormalizedCocycle f ∧ f p.probe p.probe ≠ 1}

abbrev Extension (f : p.Fibre) := Model f.2.1

theorem valid (f : p.Fibre) : Shape (p.Extension f) d e (h+1) :=
  (p.shape.diagonal_iff f.2.1 p.probe_spec).mpr f.2.2

theorem ker (f : p.Fibre) : (projection f.2.1).ker = series (p.Extension f) (h+4) :=
  (p.valid f).ker_eq p.shape _ (projection_surjective f.2.1)
    ((card_ker f.2.1).trans (vector_card 1))

theorem all_probes (f : p.Fibre) {x : p.H} (hx : Test p.H h x) : f.1 x x ≠ 1 :=
  (p.shape.diagonal_iff f.2.1 hx).mp (p.valid f)

/-- Die gesamte Wirkung auf der Faser, einschließlich der Schnitte. -/
def Linked (f g : p.Fibre) : Prop :=
  ∃ (b : p.H ≃* p.H) (w : p.H → V 1),
    ∀ x y, f.1 x y * w (x*y) = w x * w y * g.1 (b x) (b y)

theorem iso_iff (f g : p.Fibre) :
    Nonempty (p.Extension f ≃* p.Extension g) ↔ p.Linked f g := by
  rw [extension_iso_iff_cochain (p.ker f) (p.ker g)]
  constructor
  · rintro ⟨a,b,w,hw⟩
    rw [last_trivial a] at hw
    exact ⟨b,w,hw⟩
  · rintro ⟨b,w,hw⟩
    exact ⟨MulEquiv.refl _,b,w,hw⟩

def rel : Setoid p.Fibre where
  r := p.Linked
  iseqv := {
    refl := fun f => (p.iso_iff f f).mp ⟨MulEquiv.refl _⟩
    symm := fun {f g} h => (p.iso_iff g f).mp ⟨((p.iso_iff f g).mpr h).some.symm⟩
    trans := fun {f g k} h h' => (p.iso_iff f k).mp
      ⟨((p.iso_iff f g).mpr h).some.trans ((p.iso_iff g k).mpr h').some⟩ }

abbrev Branch := Quotient p.rel

def child (x : p.Branch) : Parent d e (h+1) where
  H := p.Extension x.out
  shape := p.valid x.out

theorem apart {x y : p.Branch} (i : (p.child x).H ≃* (p.child y).H) : x = y := by
  have hh : Quotient.mk p.rel x.out = Quotient.mk p.rel y.out :=
    Quotient.sound ((p.iso_iff _ _).mp ⟨i⟩)
  rwa [Quotient.out_eq,Quotient.out_eq] at hh

theorem base (x : p.Branch) :
    Nonempty (((p.child x).H ⧸ series (p.child x).H (h+4)) ≃* p.H) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (p.ker x.out).symm).trans (quotientEquiv x.out.2.1)⟩

theorem complete {G : Type} [Group G] [Finite G] (hg : Shape G d e (h+1))
    (i : p.H ≃* (G ⧸ series G (layers d e h).length)) :
    ∃ x : p.Branch, Nonempty ((p.child x).H ≃* G) := by
  have hs := hg.size
  rw [layers_step] at hs
  have hl := hs.last
  have hz := series_last_elementary hl.2
  obtain ⟨a⟩ := elementary_iso (G := V 1) (H := series G (layers d e h).length)
    ((vector_card 1).trans hl.1.symm) vector_sq hz.2.2.2
  obtain ⟨f,hf,⟨j⟩⟩ := extension_exists _ hz.2.1 a i
  have hd := (p.shape.diagonal_iff hf p.probe_spec).mp (hg.iso j.symm)
  let g : p.Fibre := ⟨f,hf,hd⟩
  let x := Quotient.mk p.rel g
  have he : p.Linked x.out g := Quotient.exact (Quotient.out_eq x)
  exact ⟨x,⟨((p.iso_iff x.out g).mpr he).some.trans j⟩⟩

end Parent
end
end Gruppen2048.Flat
