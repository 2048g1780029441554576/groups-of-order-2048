module

public import Gruppen2048.CubicBracket
public import Gruppen2048.CubicSection
public import Gruppen2048.CubicMakeLayers
public import Gruppen2048.CubicDescend
public import Gruppen2048.CubicProduce
public import Gruppen2048.CubicStandard
public import Gruppen2048.CubicChange
public import Gruppen2048.CubicFull
public import Gruppen2048.PcShapeLift

/-! Vollständigkeit des Modells der dreistufigen Gruppen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {G : Type} [Group G] {d e h : ℕ} {s : Family d e}

namespace Frame

variable (A : Frame G s h)

theorem action_exists :
    ∃ B : ActionData d e h, ∀ g a,
      g * A.j a = A.j (a + A.inc (B (A.point g) (A.proj a))) * g := by
  obtain ⟨f,hm,ha,hg,hk,hf⟩ := A.bracket_exists
  obtain ⟨B,hB⟩ := descend_action A.point A.proj A.point_onto A.proj_surj
    A.point_mul f hm ha hg hk
  exact ⟨B,fun g a => by rw [hB,hf]⟩

theorem model_exists :
    ∃ (L : Layers A.Middle e h) (B : ActionData d e h), ∃ t, ∃ u : L.Law B t,
      Layers.Over u s ∧ Nonempty (Layers.Model u ≃* G) := by
  obtain ⟨L,hi,hp⟩ := layers_of_exact A.inc A.proj A.inc_inj A.proj_surj A.inc_exact
  obtain ⟨B,hB⟩ := A.action_exists
  obtain ⟨r,t,h0,hr,ht,ho,hbij⟩ := A.section_exists
  have hc : ∀ x a, r x * A.j a = A.j (a + L.inc (B x (L.proj a))) * r x := by
    intro x a
    have he := hB (r x) a
    rw [hr] at he
    rw [hi,hp]
    exact he
  obtain ⟨u,he⟩ := Layers.model_of_section L B A.j r t A.j_add h0 hc ht hbij
  refine ⟨L,B,t,u,?_,he⟩
  intro x y
  rw [hp,ho]

include A in
theorem standard_exists :
    ∃ (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h), ∃ t, ∃
      u : (standardLayers S).Law B t,
      Layers.Over u s ∧ Nonempty (Layers.Model u ≃* G) := by
  obtain ⟨L,B,t,u,hu,⟨a⟩⟩ := A.model_exists
  obtain ⟨f,hi,hp⟩ := L.standard_equiv
  obtain ⟨v,hv,⟨b⟩⟩ := Layers.change_layers (standardLayers L.square) L B t u hu f hi hp
  exact ⟨L.square,B,_,v,hv,⟨b.trans a⟩⟩

end Frame

/-- Sämtliche Gruppen mit drei vorgegebenen Schichten entstehen im Standardmodell.
Die Verträglichkeit und die Erzeugung der letzten Schicht sind dabei notwendig. -/
theorem shape_iff_model [Finite G] :
    PC.HasShape G [d,e,h] ↔
      ∃ (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h), ∃ t, ∃
        u : (standardLayers S).Law B t,
        Layers.Over u s ∧ Compatible s S B ∧ Full S B ∧ Nonempty (Layers.Model u ≃* G) := by
  constructor
  · intro hg
    obtain ⟨s,⟨A⟩⟩ := frame_exists hg
    obtain ⟨S,B,t,u,hu,⟨a⟩⟩ := A.standard_exists
    obtain ⟨hc,hf⟩ := (Layers.Model.exists_shape_iff s S B).mp ⟨t,u,hu,hg.iso a.symm⟩
    exact ⟨s,S,B,t,u,hu,hc,hf,⟨a⟩⟩
  · rintro ⟨s,S,B,t,u,hu,_,hf,⟨a⟩⟩
    exact (Layers.Model.shape hu hf).iso a

end Gruppen2048.Binary.Third
