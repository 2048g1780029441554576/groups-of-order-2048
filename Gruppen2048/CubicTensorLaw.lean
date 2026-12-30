module

public import Gruppen2048.CubicTensorDefs

/-! Die Tensorfunktion eines Tripels bestimmt den Träger, die Verträglichkeit
und die zulässigen Basiswechsel. Alle Aussagen beruhen darauf, dass die
Quadrate die mittlere Schicht additiv erzeugen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Lineare Abbildungen auf der mittleren Schicht stimmen überein, sobald sie
auf allen Quadraten übereinstimmen. -/
theorem tensor_quad_ext (s : Family d e) {M : Type*} [AddCommGroup M] [Module F M]
    {f g : Vec e →ₗ[F] M} (h : ∀ x, f (quad s x) = g (quad s x)) : f = g := by
  have ht : AddSubgroup.closure (Set.range (quad s)) ≤ (f - g).toAddMonoidHom.ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x,rfl⟩
    change f (quad s x) - g (quad s x) = 0
    rw [h x,sub_self]
  rw [quad_span] at ht
  exact LinearMap.ext fun w => sub_eq_zero.mp (ht (AddSubgroup.mem_top w))

/-- Der von der Tensorfunktion erzeugte Unterraum ist der Träger. -/
theorem tensor_span (s : Family d e) (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1) :
    tensorSpan (tensorFn s S B) = LinearMap.range (supportMap S B) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_range_self (supportMap S B) (quad s x)
  · intro p hp
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hp
    -- Das Urbild des Aufspanns enthält alle Quadrate, also die ganze Schicht.
    have ht : AddSubgroup.closure (Set.range (quad s)) ≤
        ((tensorSpan (tensorFn s S B)).comap (supportMap S B)).toAddSubgroup := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨x,rfl⟩
      change supportMap S B (quad s x) ∈
        Submodule.span F (Set.range (tensorFn s S B))
      exact Submodule.subset_span ⟨x,rfl⟩
    rw [quad_span] at ht
    have hw := ht (AddSubgroup.mem_top w)
    exact hw

/-- Die Polarisierung der Tensorfunktion ist das Bild der Kommutatorform. -/
theorem tensor_pol_eq (s : Family d e) (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1)
    (x y : Vec d) :
    tensorPol (tensorFn s S B) x y = supportMap S B (cross s x y + cross s y x) := by
  change supportMap S B (quad s (x + y)) - supportMap S B (quad s x) -
    supportMap S B (quad s y) = supportMap S B (cross s x y + cross s y x)
  rw [motion_quad_add,
    LinearMap.map_add (supportMap S B) (quad s x + quad s y) (cross s x y + cross s y x),
    LinearMap.map_add (supportMap S B) (quad s x) (quad s y),
    sub_sub,add_sub_cancel_left]

/-- Die linke Seite des Tensorgesetzes ist der skalare Wert der linken Seite
der Verträglichkeitsgleichung. -/
theorem tensor_law_value (s : Family d e) (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1)
    (x y : Vec d) :
    (tensorPol (tensorFn s S B) x y).2 +
        ((tensorPol (tensorFn s S B) x y).1 x + (tensorFn s S B x).1 y) =
      toField (S (cross s x y + cross s y x) +
        (B x (cross s x y + cross s y x) + B y (quad s x))) := by
  rw [tensor_pol_eq]
  change toField (S (cross s x y + cross s y x)) +
      (toField (B x (cross s x y + cross s y x)) + toField (B y (quad s x))) =
    toField (S (cross s x y + cross s y x) +
      (B x (cross s x y + cross s y x) + B y (quad s x)))
  rw [LinearMap.map_add toField (S (cross s x y + cross s y x))
      (B x (cross s x y + cross s y x) + B y (quad s x)),
    LinearMap.map_add toField (B x (cross s x y + cross s y x)) (B y (quad s x))]

/-- Das Tensorgesetz ist gleichwertig zur Verträglichkeit des Tripels. -/
theorem tensor_law_iff (s : Family d e) (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1) :
    tensorLaw (tensorFn s S B) ↔ Compatible s S B := by
  constructor
  · intro h x y
    exact toField_inj ((tensor_law_value s S B x y).symm.trans
      ((h x y).trans (map_zero toField).symm))
  · intro h x y
    exact (tensor_law_value s S B x y).trans
      ((congrArg (fun z => toField z) (h x y)).trans (map_zero toField))

/-- Die Tensorfunktion eines Tripels erfüllt stets das Tensorgesetz. -/
theorem Datum.tensor_law (A : Datum d e 1) : tensorLaw (tensorFn A.s A.S A.B) :=
  (tensor_law_iff A.s A.S A.B).mpr A.ok

/-- Ein Basiswechsel der ersten Schicht setzt sich genau dann zu einem
zulässigen Basiswechsel fort, wenn er Zeilenraum und Tensorfunktion
ineinander überführt. -/
theorem tensor_move_iff (A D : Datum d e 1) (P : Vec d ≃ₗ[F] Vec d) :
    ((middleSpace A.s).map (changeCoeffs P 1) = middleSpace D.s ∧
      tensorMove P (tensorFn A.s A.S A.B) = tensorFn D.s D.S D.B) ↔
    ∃ g : Changes3 d e 1, g.1 = P ∧ A.Admits D g := by
  constructor
  · rintro ⟨hE,ht⟩
    obtain ⟨Q,hQ⟩ := (middle_match_iff A.s D.s P).mp hE
    -- Auf den Quadraten ist die Trägerbedingung die Gleichung der Tensorfunktionen.
    have hf : (pullPair P).comp (supportMap A.S A.B) =
        (supportMap D.S D.B).comp Q.toLinearMap := by
      refine tensor_quad_ext A.s ?_
      intro x
      have hx := congrFun ht (P x)
      change pullPair P (supportMap A.S A.B (quad A.s (P.symm (P x)))) =
        supportMap D.S D.B (quad D.s (P x)) at hx
      rw [LinearEquiv.symm_apply_apply] at hx
      change pullPair P (supportMap A.S A.B (quad A.s x)) =
        supportMap D.S D.B (Q (quad A.s x))
      rw [hQ x]
      exact hx
    refine ⟨(P,Q,LinearEquiv.refl F (Vec 1)),rfl,?_⟩
    refine (Datum.admits_iff_support A D (P,Q,LinearEquiv.refl F (Vec 1))).mpr ⟨hQ,?_⟩
    intro w
    exact LinearMap.congr_fun hf w
  · rintro ⟨g,rfl,hg⟩
    obtain ⟨hq,hs⟩ := (Datum.admits_iff_support A D g).mp hg
    refine ⟨(middle_match_iff A.s D.s g.1).mpr ⟨g.2.1,hq⟩,?_⟩
    funext y
    change pullPair g.1 (supportMap A.S A.B (quad A.s (g.1.symm y))) =
      supportMap D.S D.B (quad D.s y)
    rw [hs,hq,LinearEquiv.apply_symm_apply]

end Gruppen2048.Binary.Third
