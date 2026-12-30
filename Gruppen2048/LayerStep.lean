module

public import Gruppen2048.LayerFrame

/-! Isomorphismen mit vorgegebenem ersten Basiswechsel. Die vierte
Schicht darf mehrdimensional sein. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model FactorModel
open scoped commutatorElement

variable {d e h k : ℕ}

abbrev Parent (p : Fourth.Label d e h k) := Third.Label.GroupOf p.1

def Step (p q : Fourth.Label d e h k) (P : First d) : Prop :=
  ∃ (i : Parent p ≃* Parent q) (U : V k ≃* V k)
    (j : Fourth.Label.GroupOf p ≃* Fourth.Label.GroupOf q),
    (∀ x, (i x).val.1 = P x.val.1) ∧ Induces U i j

variable {p q r : Fourth.Label d e h k} {P R : First d}

theorem Step.refl (p : Fourth.Label d e h k) : Step p p 1 :=
  ⟨MulEquiv.refl _,MulEquiv.refl _,MulEquiv.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Step.trans (hp : Step p q P) (hq : Step q r R) : Step p r (R*P) := by
  obtain ⟨i,U,j,hi,hj⟩ := hp
  obtain ⟨i',U',j',hi',hj'⟩ := hq
  refine ⟨i.trans i',U.trans U',j.trans j',fun x => ?_,fun z => ?_,fun x => ?_⟩
  · rw [MulEquiv.trans_apply,hi',hi]; rfl
  · rw [MulEquiv.trans_apply,hj.on_kernel,hj'.on_kernel]; rfl
  · rw [MulEquiv.trans_apply,hj'.on_quotient,hj.on_quotient]; rfl

theorem Step.symm (hp : Step p q P) : Step q p P⁻¹ := by
  obtain ⟨i,U,j,hi,hj⟩ := hp
  refine ⟨i.symm,U.symm,j.symm,fun x => ?_,fun z => ?_,fun x => ?_⟩
  · obtain ⟨x,rfl⟩ := i.surjective x
    rw [i.symm_apply_apply,hi]
    simp
  · apply j.injective
    rw [j.apply_symm_apply,hj.on_kernel,U.apply_symm_apply]
  · apply i.injective
    rw [i.apply_symm_apply,← hj.on_quotient,j.apply_symm_apply]

theorem iso_iff_step (p q : Fourth.Label d e h k) :
    Nonempty (Fourth.Label.GroupOf p ≃* Fourth.Label.GroupOf q) ↔ ∃ P, Step p q P := by
  constructor
  · rintro ⟨j⟩
    obtain ⟨U,i,hj⟩ := induced_of_map j (by
      rw [Fourth.Label.kernel,Fourth.Label.kernel,series_iso])
    obtain ⟨f,hf⟩ := iso_kernel (p.1.1.over p.1.2) (q.1.1.over q.1.2)
      p.1.1.full q.1.1.full i
    obtain ⟨P,w,hi⟩ := iso_point i f hf
    exact ⟨P,i,U,j,fun x => congrArg Prod.fst (hi x),hj⟩
  · rintro ⟨_,_,_,j,_⟩
    exact ⟨j⟩

theorem step_iff_cochain (p q : Fourth.Label d e h k) (P : First d) :
    Step p q P ↔ ∃ (i : Parent p ≃* Parent q) (U : V k ≃* V k) (b : Parent p → V k),
      (∀ x, (i x).val.1 = P x.val.1) ∧
      ∀ x y, U (p.2.val x y) * b (x*y) = b x * b y * q.2.val (i x) (i y) := by
  constructor
  · rintro ⟨i,U,j,hi,hj⟩
    exact ⟨i,U,_,hi,cochainOfIso_spec hj⟩
  · rintro ⟨i,U,b,hi,hb⟩
    exact ⟨i,U,_,hi,isoOfCochain_induces _ _ _ _ b hb⟩

theorem layer_maps (i : Parent p ≃* Parent q) (hi : ∀ x, (i x).val.1 = P x.val.1) :
    ∃ (Q : First e) (Z : First h), p.1.1.Admits q.1.1 (P,Q,Z) ∧
      ∀ z, i (lastElt (p.1.1.law p.1.2) z) = lastElt (q.1.1.law q.1.2) (Z z) := by
  have hp := p.1.1.over p.1.2
  have hq := q.1.1.over q.1.2
  obtain ⟨f,hf⟩ := iso_kernel hp hq p.1.1.full q.1.1.full i
  obtain ⟨Z,hZ⟩ := iso_last hp hq p.1.1.full q.1.1.full i f hf
  obtain ⟨P',w,hw⟩ := iso_point i f hf
  have he : P = P' := by
    apply LinearEquiv.ext
    intro x
    let g : Parent p := Third.Layers.Model.lift _ x
    exact (hi g).symm.trans (congrArg Prod.fst (hw g))
  subst P'
  obtain ⟨Q,h⟩ := witness_of_coordinates hp hq hZ (iso_zero i P f w hw)
    (iso_action i P f w hf hw) (iso_factor i P f w hw)
  exact ⟨Q,Z,⟨h.quad_eq,h.square_eq,h.action_eq⟩,fun z =>
    (hf _).trans (congrArg (kernelElt _) (hZ z))⟩

theorem map_last {Z : First h} {U : V k ≃* V k}
    {i : Parent p ≃* Parent q} {j : Fourth.Label.GroupOf p ≃* Fourth.Label.GroupOf q}
    (hi : ∀ x, (i x).val.1 = P x.val.1)
    (hz : ∀ z, i (lastElt (p.1.1.law p.1.2) z) = lastElt (q.1.1.law q.1.2) (Z z))
    (hj : Induces U i j) :
    (∀ z, U (Multiplicative.ofAdd ((read p).T z)) =
      Multiplicative.ofAdd ((read q).T (Z z))) ∧
    (∀ x z, U (Multiplicative.ofAdd ((read p).C x z)) =
      Multiplicative.ofAdd ((read q).C (P x) (Z z))) := by
  have he (x : Fourth.Label.GroupOf p) : (j x).q = i x.q := hj.on_quotient x
  constructor
  · intro z
    let x := FactorModel.lift p.2.property.1 (lastElt (p.1.1.law p.1.2) z)
    have hx : (j x).q = lastElt (q.1.1.law q.1.2) (Z z) := (he x).trans (hz z)
    rw [(read_spec p).1,(read_spec q).1]
    apply inclusion_injective q.2.property.1
    change inclusion _ (U (square p.2.val z)) = inclusion _ (square q.2.val (Z z))
    rw [← hj.on_kernel,← square_eq p.2.property.1 x z rfl,map_pow,square_eq _ _ _ hx]
  · intro v z
    let x := FactorModel.lift p.2.property.1 (lastElt (p.1.1.law p.1.2) z)
    let y := FactorModel.lift p.2.property.1 (Third.Layers.Model.lift (p.1.1.law p.1.2) v)
    have hx : (j x).q = lastElt (q.1.1.law q.1.2) (Z z) := (he x).trans (hz z)
    have hy : (j y).q.val.1 = P v := by rw [he,hi]; rfl
    rw [← hy,(read_spec q).2.1,show (read p).C v z = (bracket p.2.val z y.q).toAdd
      from (read_spec p).2.1 y.q z]
    apply inclusion_injective q.2.property.1
    change inclusion _ (U (bracket p.2.val z y.q)) = inclusion _ (bracket q.2.val (Z z) (j y).q)
    rw [← hj.on_kernel,← bracket_eq p.2.property.1 x z rfl y,map_commutatorElement,
      bracket_eq _ _ _ hx]

theorem Step.link (h : Step p q P) : Link (base p) (base q) P := by
  obtain ⟨i,U,j,hi,hj⟩ := h
  obtain ⟨Q,Z,hQ,hZ⟩ := layer_maps (p := p) (q := q) i hi
  exact ⟨Q,Z,U,hQ,map_last (p := p) (q := q) hi hZ hj⟩

end Gruppen2048.Binary.Fourth.Layer
