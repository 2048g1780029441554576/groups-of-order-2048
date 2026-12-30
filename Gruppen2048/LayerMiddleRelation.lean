module

public import Gruppen2048.LayerInfKer
public import Gruppen2048.LayerOrigin

/-! Eindeutigkeit über der mittleren Gruppe bis auf quadratische
Spalten und Schnittwechsel. Die dritte Scherung wirkt hierbei durch
die Quadrate und die Kommutatoren des Elternteils. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model
open scoped commutatorElement

variable {d e h k : ℕ} {s : Family d e} {ω : Cubic d k}

abbrev MidInput (s : Family d e) (ω : Cubic d k)
    (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k) :=
  (middle s).Input Multiplicative.toAdd S B (multi ω)

theorem mid_unique {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k}
    {f f' : Twist s → Twist s → Vec k} (hω : IsTri ω)
    (hf : MidInput s ω S B f) (hf' : MidInput s ω S B f') :
    ∃ p : Pair d → Vec k, Exact (fun x y => f x y - topAdd f' p x y) := by
  obtain ⟨t,ht,he⟩ := hf.packed (multi_reduced hω) (fun _ _ => rfl) rfl
  obtain ⟨u,hu,hu'⟩ := hf'.packed (multi_reduced hω) (fun _ _ => rfl) rfl
  obtain ⟨p,hp⟩ := mid_compare hu ht
  refine ⟨p,exact_chain he (exact_chain hp ?_)⟩
  obtain ⟨b,hb⟩ := hu'
  refine ⟨-b,fun x y => ?_⟩
  have hh := hb x y
  unfold adjust at hh
  change f' x y - unpackMid s S B u x y + b (x*y) - b x - b y = 0 at hh
  simp only [adjust,topAdd,Pi.neg_apply]
  exact Eq.trans (by abel) ((congrArg Neg.neg hh).trans neg_zero)

variable (A : Datum d e h) (g : Pair d → Vec h)

theorem parent_square (w : Vec e) :
    (parent A g).factor (firstFactor A.s w) (firstFactor A.s w) = A.S w := by
  have he : (parent A g).s (firstFactor A.s w) =
      kernelElt (A.law g) (carrierPair A.S w 0) := rfl
  rw [Chart.factor,he,← sq,kernel_square]
  exact (parent A g).z_j (A.S w)

theorem parent_skew (x : Twist A.s) (w : Vec e) :
    (parent A g).factor x (firstFactor A.s w) - (parent A g).factor (firstFactor A.s w) x =
      A.B x.2 w := by
  let D := parent A g
  let y := firstFactor A.s w
  have hh : ⁅D.s x,D.s y⁆ = D.j (A.B x.2 w) :=
    kernel_comm (A.law g) (carrierPair A.S w 0) (D.s x)
  have he : D.s x * D.s y = D.j (A.B x.2 w) * (D.s y * D.s x) := by
    rw [← hh,commutatorElement_def]
    simp [mul_assoc]
  change D.z (D.s x * D.s y) - D.z (D.s y * D.s x) = _
  rw [he,D.coord,add_sub_cancel_right]

def lastAction (a : Vec h →ₗ[F] Vec k) : ActionData d e k where
  toFun x := a.comp (A.B x)
  map_add' x y := by ext w; simp
  map_smul' c x := by ext w; simp

theorem mid_shift {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k}
    {f : Twist A.s → Twist A.s → Vec k} (hf : MidInput A.s ω S B f)
    (a : Vec h →ₗ[F] Vec k) :
    MidInput A.s ω (S + a.comp A.S)
      (B + lastAction A a) (fun x y => f x y + a ((parent A g).factor x y)) := by
  refine ⟨⟨fun x => by rw [hf.left,(parent A g).norm_factor.left,map_zero,add_zero],
    fun x => by rw [hf.right,(parent A g).norm_factor.right,map_zero,add_zero]⟩,?_,?_,?_⟩
  · intro x y z
    have hh := congrArg a ((parent A g).factor_assoc x y z)
    have he := hf.law x y z
    simp only [diff,map_add,map_sub,map_zero] at hh
    unfold diff at he ⊢
    dsimp only
    exact Eq.trans (by abel) ((congrArg₂ (· + ·) he hh).trans (add_zero _))
  · intro w
    rw [hf.sq]
    change S w + a ((parent A g).factor (firstFactor A.s w) (firstFactor A.s w)) = _
    rw [parent_square]
    rfl
  · intro x w
    rw [add_sub_add_comm,hf.skew,← map_sub]
    change B x.2 w + a ((parent A g).factor x (firstFactor A.s w) -
      (parent A g).factor (firstFactor A.s w) x) = _
    rw [parent_skew]
    rfl

#print axioms mid_shift
#print axioms mid_unique

end Gruppen2048.Binary.Fourth.Layer
