module

public import Gruppen2048.FifthCore
public import Gruppen2048.FifthTwist
public import Gruppen2048.Parent

/-!
# Zählung über der kleinen Kerngruppe G/N₀

Jede Gruppe mit P₅ = 1 ist eine Erweiterung von G/N₀ durch den abelschen
Radikalteil N₀. Weil N₀ charakteristisch ist, sind zwei solche Erweiterungen
mit derselben Wirkung genau dann isomorph, wenn ihre Klassen in H² in einer
Bahn der verträglichen Paare liegen. Diese Gruppe wirkt linear.
-/

@[expose] public section

namespace Gruppen2048.Fifth

open scoped commutatorElement

/-! ### Der Quotient nach N₀ -/

section Quotient

variable {G : Type} [Group G] (h : Five G)

/-- G/N₀ hat höchstens Klasse drei. -/
theorem quotient_ends : series (G ⧸ radical h) 3 = ⊥ :=
  (series_quotient_eq_bot_iff _ _).mpr (third_le_radical h)

/-- Die ersten beiden Schichten bleiben beim Übergang zu G/N₀ erhalten. -/
theorem quotient_layers [Finite G] {j : ℕ} (hj : j < 2) :
    Nat.card (series (G ⧸ radical h) j) / Nat.card (series (G ⧸ radical h) (j+1)) =
      Nat.card (series G j) / Nat.card (series G (j+1)) :=
  series_layer_order_quotient (radical_le h) hj

/-- Hat N₀ in P₂ den Index zwei, so ist die dritte Schicht von G/N₀ eindimensional. -/
theorem quotient_line [Finite G] (hi : (radical h).relIndex (series G 2) = 2) :
    Nat.card (series (G ⧸ radical h) 2) = 2 := by
  have h1 := series_quotient_card_mul (radical_le h)
  have h2 := Subgroup.relIndex_mul_card (radical h) (series G 2)
  rw [inf_eq_left.mpr (radical_le h),hi] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)

theorem quotient_line_cyc [Finite G] (h : Pair G) (hc : Cyc G) :
    Nat.card (series (G ⧸ radical h.toFive) 2) = 2 := quotient_line h.toFive (cyc_index h hc)

end Quotient

/-! ### Isomorphie als Bahnenfrage -/

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}

/-- Der Kern der Erweiterung ist der Radikalteil einer Gruppe der Klasse höchstens fünf. -/
def Good (f : cocycles φ) : Prop := ∃ h : Five (Ext f), radical h = (Ext.proj f).ker

theorem iso_iff_orbit {f f' : cocycles φ} (hf : Good f) (hf' : Good f') :
    Nonempty (Ext f ≃* Ext f') ↔
      ∃ g : pairs φ, g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk f' := by
  obtain ⟨h,hr⟩ := hf
  obtain ⟨h',hr'⟩ := hf'
  rw [← same_iff]
  exact ⟨fun ⟨e⟩ => ⟨e,by rw [← hr,← hr',radical_map h h' e]⟩,fun ⟨e,_⟩ => ⟨e⟩⟩

theorem good_iso {G H : Type} [Group G] [Group H] (h : Five G) (e : G ≃* H) : Five H :=
  ⟨by rw [← series_iso e,h.ends,Subgroup.map_bot]⟩

/-- Vollständigkeit: Jede Gruppe der Klasse höchstens fünf kommt vor. -/
theorem complete {G : Type} [Group G] (h : Five G) (i : Multiplicative A ≃* radical h)
    (j : Q ≃* G ⧸ radical h) :
    ∃ (φ : Q →* AddAut A) (f : cocycles φ), Good f ∧ Nonempty (Ext f ≃* G) := by
  obtain ⟨φ,f,e,hk,_⟩ := exists_ext (radical h)
    (fun a ha b hb => radical_commute h ha hb) i j
  refine ⟨φ,f,⟨good_iso h e.symm,?_⟩,⟨e⟩⟩
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [hk]
  exact radical_map _ h e

/-- `Good` hängt nur von der Klasse ab und ist unter den Paaren invariant. -/
theorem good_move {f f' : cocycles φ} (hf : Good f) (g : pairs φ)
    (hg : g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk f') : Good f' := by
  obtain ⟨h,hr⟩ := hf
  obtain ⟨e,he⟩ := (same_iff f f').mpr ⟨g,hg⟩
  exact ⟨good_iso h e,by rw [← he,← hr,radical_map]⟩

/-- Die zulässigen Klassen. -/
def Allowed (φ : Q →* AddAut A) : Type :=
  {c : Classes φ // ∃ f : cocycles φ, QuotientAddGroup.mk f = c ∧ Good f}

instance : MulAction (pairs φ) (Allowed φ) where
  smul g c := ⟨g • c.val,by
    obtain ⟨f,hf,hg⟩ := c.property
    exact ⟨g • f,by rw [← hf]; rfl,good_move hg g rfl⟩⟩
  one_smul c := Subtype.ext (one_smul _ _)
  mul_smul g g' c := Subtype.ext (mul_smul _ _ _)

theorem allowed_val (g : pairs φ) (c : Allowed φ) : (g • c).val = g • c.val := rfl

/-- Die Isomorphietypen über fester Kerngruppe und fester Wirkung. -/
def goodSetoid (φ : Q →* AddAut A) : Setoid {f : cocycles φ // Good f} where
  r f g := Nonempty (Ext f.val ≃* Ext g.val)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

theorem types_eq_orbits (φ : Q →* AddAut A) :
    Nat.card (Quotient (goodSetoid φ)) =
      Nat.card (Quotient (MulAction.orbitRel (pairs φ) (Allowed φ))) := by
  let c (f : {f : cocycles φ // Good f}) : Allowed φ :=
    ⟨QuotientAddGroup.mk f.val,f.val,rfl,f.property⟩
  have key (f g : {f : cocycles φ // Good f}) :
      (goodSetoid φ).r f g ↔ (MulAction.orbitRel (pairs φ) (Allowed φ)).r (c f) (c g) := by
    change Nonempty _ ↔ MulAction.orbitRel (pairs φ) (Allowed φ) (c f) (c g)
    rw [iso_iff_orbit f.property g.property,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x⁻¹,?_⟩
      rw [inv_smul_eq_iff]
      exact Subtype.ext hx.symm
    · rintro ⟨x,hx⟩
      refine ⟨x⁻¹,?_⟩
      rw [inv_smul_eq_iff]
      exact (congrArg Subtype.val hx).symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun f => Quotient.mk _ (c f)) fun f g h => Quotient.sound ((key f g).mp h)) ⟨?_,?_⟩)
  · intro u v
    refine Quotient.inductionOn₂ u v fun f g he => ?_
    exact Quotient.sound ((key f g).mpr (Quotient.exact he))
  · intro u
    refine Quotient.inductionOn u fun ⟨x,f,hf,hg⟩ => ?_
    exact ⟨Quotient.mk _ ⟨f,hg⟩,congrArg (Quotient.mk _) (Subtype.ext hf)⟩

/-- Burnside-Formel: Je Paar ist der Durchschnitt der zulässigen Klassen mit
der Untergruppe `fixedClasses` zu zählen. -/
theorem types_burnside (φ : Q →* AddAut A) [Fintype (pairs φ)] [Finite (Allowed φ)] :
    (∑ g : pairs φ, Nat.card {c : Allowed φ // c.val ∈ fixedClasses g}) =
      Nat.card (Quotient (goodSetoid φ)) * Fintype.card (pairs φ) := by
  classical
  let := Fintype.ofFinite (Allowed φ)
  let := Fintype.ofFinite (Quotient (MulAction.orbitRel (pairs φ) (Allowed φ)))
  have hfix (g : pairs φ) : Nat.card {c : Allowed φ // c.val ∈ fixedClasses g} =
      Fintype.card (MulAction.fixedBy (Allowed φ) g) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      (mem_fixed g c.val).trans ⟨fun hh => Subtype.ext hh,fun hh => congrArg Subtype.val hh⟩)
  rw [types_eq_orbits,Nat.card_eq_fintype_card]
  simp only [hfix]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (pairs φ) (Allowed φ)

end Gruppen2048.Fifth
