module

public import Gruppen2048.CubicComplete
public import Gruppen2048.CubicLinearIso

/-! Eine endliche Parametrisierung aller Gruppen mit drei vorgegebenen
Schichten. Für jedes verträgliche Tripel wird ein Faktorensystem gewählt.
Seine quadratischen Verschiebungen erfassen alle Gruppen über dem Tripel. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

structure Datum (d e h : ℕ) where
  s : Family d e
  S : Vec e →ₗ[F] Vec h
  B : ActionData d e h
  ok : Compatible s S B
  full : Full S B

variable {d e h : ℕ}

namespace Datum

variable (A : Datum d e h)

abbrev kernel := standardLayers A.S

theorem start_exists : ∃ t, ∃ u : A.kernel.Law A.B t, Layers.Over u A.s :=
  (Layers.over_iff A.kernel A.s A.B).mpr A.ok

noncomputable def start := A.start_exists.choose

theorem base : A.kernel.Law A.B A.start := A.start_exists.choose_spec.choose

theorem over_base : Layers.Over A.base A.s := A.start_exists.choose_spec.choose_spec

theorem law (a : Pair d → Vec h) : A.kernel.Law A.B (A.kernel.shifted A.start a) :=
  Layers.shifted_law A.base a

theorem over (a : Pair d → Vec h) : Layers.Over (A.law a) A.s :=
  Layers.shifted_over A.over_base a

theorem shape (a : Pair d → Vec h) : PC.HasShape (Layers.Model (A.law a)) [d,e,h] :=
  Layers.Model.shape (A.over a) A.full

theorem represents {G : Type} [Group G] {t} (u : A.kernel.Law A.B t)
    (hu : Layers.Over u A.s) (i : Layers.Model u ≃* G) :
    ∃ a : Pair d → Vec h, Nonempty (Layers.Model (A.law a) ≃* G) := by
  obtain ⟨a,ha⟩ := Layers.Model.covers_fiber A.over_base hu
  obtain ⟨b⟩ := ha.iso (A.over a) hu
  exact ⟨a,⟨b.trans i⟩⟩

instance finite (d e h : ℕ) : Finite (Datum d e h) := by
  have : Finite (Vec e →ₗ[F] Vec h) :=
    Finite.of_injective (fun a : Vec e →ₗ[F] Vec h => (a : Vec e → Vec h)) DFunLike.coe_injective
  have : Finite (ActionData d e h) :=
    Finite.of_injective (fun a : ActionData d e h => (a : Vec d → Vec e →ₗ[F] Vec h))
      DFunLike.coe_injective
  let f : Datum d e h → Family d e × (Vec e →ₗ[F] Vec h) × ActionData d e h :=
    fun a => (a.s,a.S,a.B)
  apply Finite.of_injective f
  rintro ⟨s,S,B,_,_⟩ ⟨s',S',B',_,_⟩ he
  simp only [f,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

end Datum

abbrev Label (d e h : ℕ) := Datum d e h × (Pair d → Vec h)

namespace Label

abbrev GroupOf (p : Label d e h) := Layers.Model (p.1.law p.2)

theorem shape (p : Label d e h) : PC.HasShape (GroupOf p) [d,e,h] := p.1.shape p.2

theorem complete {G : Type} [Group G] [Finite G] (hg : PC.HasShape G [d,e,h]) :
    ∃ p : Label d e h, Nonempty (GroupOf p ≃* G) := by
  obtain ⟨s,S,B,t,u,hu,hc,hf,⟨i⟩⟩ := shape_iff_model.mp hg
  let A : Datum d e h := ⟨s,S,B,hc,hf⟩
  obtain ⟨a,ha⟩ := A.represents u hu i
  exact ⟨(A,a),ha⟩

def Related (p q : Label d e h) : Prop :=
  ∃ P Q Z f l, Layers.Model.Witness (p.1.law p.2) (q.1.law q.2) p.1.s q.1.s P Q Z f l

theorem iso_iff (p q : Label d e h) : Nonempty (GroupOf p ≃* GroupOf q) ↔ Related p q :=
  Layers.Model.iso_iff_witness (p.1.over p.2) (q.1.over q.2) p.1.full q.1.full

def rel (d e h : ℕ) : Setoid (Label d e h) where
  r := Related
  iseqv := {
    refl := fun p => (iso_iff p p).mp ⟨MulEquiv.refl _⟩
    symm := by
      intro p q hp
      obtain ⟨a⟩ := (iso_iff p q).mpr hp
      exact (iso_iff q p).mp ⟨a.symm⟩
    trans := by
      intro p q r hp hq
      obtain ⟨a⟩ := (iso_iff p q).mpr hp
      obtain ⟨b⟩ := (iso_iff q r).mpr hq
      exact (iso_iff p r).mp ⟨a.trans b⟩ }

abbrev Types (d e h : ℕ) := Quotient (rel d e h)

end Label

end Gruppen2048.Binary.Third
