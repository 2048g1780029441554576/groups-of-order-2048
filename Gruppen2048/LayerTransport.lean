module

public import Gruppen2048.LayerStep

/-! Jeder graduierte Pfeil lässt sich von jedem Ausgangslabel aus heben.
Die Zielkoordinaten der dritten und vierten Schicht werden dabei gemeinsam
gewählt. Das gilt auch, wenn der vierte Basiswechsel nicht trivial ist. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model FactorModel

variable {d e h k : ℕ}

theorem lower_lift {A D : Datum d e h} {P : First d} {Q : First e} {Z : First h}
    (m : A.Admits D (P,Q,Z)) (a : Pair d → Vec h) :
    ∃ (b : Pair d → Vec h) (i : Layers.Model (A.law a) ≃* Layers.Model (D.law b)),
      (∀ x, (i x).val.1 = P x.val.1) ∧
      ∀ z, i (lastElt (A.law a) z) = lastElt (D.law b) (Z z) := by
  obtain ⟨b,f,l,h⟩ := m.sends a
  obtain ⟨w,h0,hw⟩ := normalized_lift D.kernel l h.zero
  have hp (x y : Vec d) : D.kernel.proj (f (A.kernel.shifted A.start a x y)) =
      D.kernel.proj (D.kernel.adjusted D.B (D.kernel.shifted D.start b) P w x y) := by
    rw [h.proj_eq,A.over a,proj_adjusted,hw,hw,hw,D.over b,eq_sub_iff_add_eq]
    exact h.cross_eq x y
  have hd (x : Vec d) : f (A.kernel.shifted A.start a x x) =
      D.kernel.adjusted D.B (D.kernel.shifted D.start b) P w x x := by
    rw [adjusted_diag _ _ _ _ _ h0,hw,h.diag_eq]
  obtain ⟨w',_,hz,ht⟩ := translates_corrected (A.law a) (D.law b) P f w h0
    h.intertwines hp hd
  obtain ⟨i,hi⟩ := iso_build (A.law a) (D.law b) P f w' h.intertwines ht
  refine ⟨b,i,fun x => congrArg Prod.fst (hi x),fun z => val_injective ?_⟩
  rw [hi]
  simp only [lastElt,kernelElt,val_of,map_zero,hz,add_zero,h.inc_eq]

theorem upper_lift (p : Fourth.Label d e h k) (t : Third.Label d e h)
    (i : Parent p ≃* Third.Label.GroupOf t) (U : V k ≃* V k) :
    ∃ (f : Factors t k) (j : Fourth.Label.GroupOf p ≃* Fourth.Label.GroupOf ⟨t,f⟩),
      Induces U i j := by
  let f (x y : Third.Label.GroupOf t) := U (p.2.val (i.symm x) (i.symm y))
  have hf : IsNormalizedCocycle f := by
    refine ⟨fun x => by simp [f,p.2.property.1.one_left],
      fun x => by simp [f,p.2.property.1.one_right],?_⟩
    intro x y z
    simp only [f,map_mul i.symm,← map_mul U,p.2.property.1.assoc]
  have hb (x y : Parent p) : U (p.2.val x y) * (1 : V k) = 1 * 1 * f (i x) (i y) := by
    simp [f]
  obtain ⟨j,hj⟩ := (iso_inducing_iff p.2.property.1 hf U i).mpr ⟨fun _ => 1,hb⟩
  have ht := (Fourth.shape_iff hf (t.1.over t.2) t.1.full).mp ((Fourth.Label.shape p).iso j)
  exact ⟨⟨f,hf,ht⟩,j,hj⟩

theorem Link.lift {p : Fourth.Label d e h k} {a : Frame d e h k} {P : First d}
    (m : Link (base p) a P) : ∃ q, base q = a ∧ Step p q P := by
  obtain ⟨D,s⟩ := a
  obtain ⟨Q,Z,U,had,hT,hC⟩ := m
  obtain ⟨b,i,hi,hz⟩ := lower_lift (A := p.1.1) (D := D) had p.1.2
  obtain ⟨f,j,hj⟩ := upper_lift p (D,b) i U
  let q : Fourth.Label d e h k := ⟨(D,b),f⟩
  obtain ⟨ht,hc⟩ := map_last (p := p) (q := q) (P := P) (Z := Z) hi hz hj
  refine ⟨q,congrArg (Sigma.mk D (β := fun A => Next A k)) (next_ext (r := read q) (s := s) ?_ ?_),
    i,U,j,hi,hj⟩
  · apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := Z.surjective z
    exact congrArg Multiplicative.toAdd ((ht z).symm.trans (hT z))
  · apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := P.surjective x
    obtain ⟨z,rfl⟩ := Z.surjective z
    exact congrArg Multiplicative.toAdd ((hc x z).symm.trans (hC x z))

end Gruppen2048.Binary.Fourth.Layer
