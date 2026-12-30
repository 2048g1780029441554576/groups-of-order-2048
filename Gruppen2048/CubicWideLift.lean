module

public import Gruppen2048.CubicWideDiagonal

/-! Lift a change of the active variables through the abelian kernel
and check a diagonal witness for an affine fixed point. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Diagonal

open Pairing Layers Layers.Model

variable {d r : ℕ} {s : Family d 2} {L : Vec d →ₗ[F] Vec r} {p : Factors r}
  {a : First r} {Q : First 2}

structure Lift (p : Factors r) (a : First r) (Q : First 2)
    (l : Vec r → Vec 2) (u : Vec 2 → Vec 2) : Prop where
  quad : ∀ x, Q (p.form x x) = p.form (a x) (a x)
  action : ∀ x y, Q (mult (p.sign x) y) = mult (p.sign (a x)) (Q y)
  zero : l 0 = 0
  base : u 0 = 0
  add : ∀ x y, Q (carrierTwist Id₂ x y) + u (x+y) = u x + u y + carrierTwist Id₂ (Q x) (Q y)
  cross : ∀ x y, Q (p.form x y) + l (x+y) = l x + l y + p.form (a x) (a y)
  diag : ∀ x, u (p.form x x) = l x + mult (p.sign (a x)) (l x)

namespace Lift

variable {l : Vec r → Vec 2} {u : Vec 2 → Vec 2} (H : Lift p a Q l u)

include H

theorem transport : ∃ f : Carrier Id₂ ≃+ Carrier Id₂, ∀ x y,
    f (carrierPair Id₂ x y) = carrierPair Id₂ (Q x) (Q y + u x) := by
  let f : Carrier Id₂ →+ Carrier Id₂ := {
    toFun := fun b => carrierPair Id₂ (Q (carrierBase b)) (Q (carrierFibre b) + u (carrierBase b))
    map_zero' := by simp only [carrierBase_zero,carrierFibre_zero,map_zero,H.base,add_zero]; rfl
    map_add' := by
      intro b c
      apply carrier_ext
      · simp only [carrierBase_add,carrierBase_pair,map_add]
      · simp only [carrierFibre_add,carrierBase_add,carrierFibre_pair,carrierBase_pair,map_add]
        rw [add_assoc,H.add]
        abel }
  have hf : Function.Injective f := by
    intro b c he
    have hb : carrierBase b = carrierBase c := Q.injective (congrArg carrierBase he)
    have hh : Q (carrierFibre b) + u (carrierBase b) =
        Q (carrierFibre c) + u (carrierBase c) := congrArg carrierFibre he
    rw [hb] at hh
    exact carrier_ext hb (Q.injective (add_right_cancel hh))
  exact ⟨AddEquiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun _ _ => rfl⟩

variable (h : Represents s L p) (P : First d) (hp : ∀ x, L (P x) = a (L x))

include hp

theorem graded : (model h).Admits (model h) (P,Q,Q) := by
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro x
    change Q (Binary.cross s x x) = Binary.cross s (P x) (P x)
    rw [h,h,hp,H.quad]
  · intro x w
    change Q (p.B L x w) = p.B L (P x) (Q w)
    rw [Factors.at_B,Factors.at_B,hp,H.action]

theorem fixed :
    ∃ x : (model h).space, (⟨(P,Q,Q),H.graded h P hp⟩ : (model h).stabilizer) • x = x := by
  have ho : Over (p.law L) s := fun x y => (h x y).symm
  obtain ⟨b,hb,_⟩ := diagonal_param (model h).over_base ho
  obtain ⟨f,hf⟩ := H.transport
  refine ⟨(model h).point b, ((model h).smul_iff _ _ _).mpr ?_⟩
  refine ⟨f,fun x => l (L x),⟨⟨(H.graded h P hp).quad_eq,(H.graded h P hp).square_eq,(H.graded h P hp).action_eq⟩,?_,?_,by rw [map_zero,H.zero],?_,?_⟩⟩
  · intro z
    change f (carrierPair Id₂ 0 z) = carrierPair Id₂ 0 (Q z)
    rw [hf,H.base,map_zero,add_zero]
  · intro y
    exact congrArg carrierBase (hf (carrierBase y) (carrierFibre y))
  · intro x y
    change Q (Binary.cross s x y) + l (L (x+y)) = l (L x) + l (L y) + Binary.cross s (P x) (P y)
    rw [h,h,hp,hp,map_add L,H.cross]
  · intro x
    change f ((model h).kernel.shifted (model h).start b x x) =
      (model h).kernel.inc (l (L x) + p.B L (P x) (l (L x))) +
        (model h).kernel.shifted (model h).start b (P x) (P x)
    rw [shifted_diag,shifted_diag,← hb,← hb]
    dsimp only [Datum.kernel]
    rw [Factors.on_diag,Factors.on_diag,hf,Factors.at_B,hp,map_zero,zero_add,H.quad,H.diag,
      standardLayers_inc]
    have he (v w : Vec 2) : carrierPair Id₂ v w = carrierPair Id₂ 0 w + carrierPair Id₂ v 0 := by
      apply carrier_ext
      · simp
      · simp [carrierFibre_add,carrierTwist_zero_left]
    exact he _ _

theorem score_eq (P' : parent s) (hP : P'.val = P) (hd : Module.finrank F (solveSpace s) = 2)
    {m : ℕ} {ps : Places} {rs ss ts zs : List ℕ} {bs : List (List ℕ)}
    (hg : GoodPlaces d m ps) (hr : SolveRows hg s rs)
    (hs : SolutionColumns (model h) ss bs) (ht : Encodes P ts) (hz : Encodes Q⁻¹ zs) :
    parentScore 2 P' = linearValue (2*m) (systemWords d 2 2 m ps rs ss bs (transpose d ts) zs) := by
  let g : (model h).stabilizer := ⟨_,H.graded h P hp⟩
  obtain ⟨x,hx⟩ := H.fixed h P hp
  have he : g.val.1 = P := rfl
  rw [unique h hd,hP,← he,Wide.score_eq,← Datum.fixed_pow,← MulAction.fixedBy_inv,Datum.fixed_pow]
  exact term_words_fixed g⁻¹ hg hr hs (transpose_dual ht) hz
    ⟨x,by rw [inv_smul_eq_iff]; exact hx.symm⟩

#print axioms score_eq

end Lift

end Gruppen2048.Binary.Third.Wide.Diagonal
