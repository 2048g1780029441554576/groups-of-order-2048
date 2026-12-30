module

public import Gruppen2048.LayerCentralTest

/-! Die Scherparameter a,b addieren sich bei Komposition. Sind
beide null, bleibt genau eine zentrale Scherung des Elternteils. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {d e h : ℕ} (A : Datum d e h) (g : Pair d → Vec h)

def Marked (i : Layers.Model (A.law g) ≃* Layers.Model (A.law g))
    (a : Vec d →ₗ[F] Vec e) (b : Vec e →ₗ[F] Vec h) : Prop :=
  ∃ w, Above (parent A g) (parent A g) i (midMove A.s a) w ∧
    ∀ v, w (firstFactor A.s v) = b v

variable {A g} {i j : Layers.Model (A.law g) ≃* Layers.Model (A.law g)}
  {a c : Vec d →ₗ[F] Vec e} {b f : Vec e →ₗ[F] Vec h}

theorem Marked.first (hi : Marked A g i a b) (u) : (i u).val.1 = u.val.1 :=
  congrArg Prod.snd (hi.choose_spec.1.down u)

theorem Marked.trans (hi : Marked A g i a b) (hj : Marked A g j c f) :
    Marked A g (i.trans j) (a+c) (b+f) := by
  obtain ⟨w,hw,hb⟩ := hi
  obtain ⟨v,hv,hf⟩ := hj
  refine ⟨fun x => w x + v (midMove A.s a x),⟨fun x => ?_,fun x => ?_⟩,fun y => ?_⟩
  · rw [MulEquiv.trans_apply,hv.down,hw.down]
    generalize (parent A g).π x = y
    change (y.1+a y.2+c y.2,y.2) = (y.1+(a+c) y.2,y.2)
    rw [LinearMap.add_apply,add_assoc]
  · rw [MulEquiv.trans_apply,hv.coord,hw.coord,hw.down,add_assoc]
  · dsimp only
    rw [midMove_fst,hb,hf,LinearMap.add_apply]

theorem midMove_zero (s : Family d e) (x : Twist s) : midMove s 0 x = x := by
  change (x.1 + (0 : Vec e),x.2) = x
  rw [add_zero]
  rfl

theorem marked_zero_iff :
    Marked A g i 0 0 ↔ ∃ l, i = shear (A.law g) l := by
  let D := parent A g
  let H := middle A.s
  constructor
  · rintro ⟨w,hw,hb⟩
    have ha (x y) : w (x*y) = w x + w y := by
      have hh := hw.shift x y
      rw [midMove_zero,midMove_zero,add_comm (D.factor x y)] at hh
      exact add_right_cancel hh
    have he (x) : w x = w (H.s (H.π x)) := by
      calc
        w x = w (H.j (H.z x) * H.s (H.π x)) := congrArg w (H.split x).symm
        _ = _ := by rw [ha,show w (H.j _) = 0 from hb _,zero_add]
    obtain ⟨l,hl⟩ := descend_linear (fun x : Vec d => w (H.s (Multiplicative.ofAdd x))) hw.zero
      (fun x y => by
        let u := H.s (Multiplicative.ofAdd x)
        let v := H.s (Multiplicative.ofAdd y)
        exact (he (u*v)).symm.trans (ha u v))
    refine ⟨l,MulEquiv.ext fun x => ?_⟩
    have hz : D.z (i x) = l x.val.1 + D.z x := by
      rw [hw.coord,he,add_comm,hl]
      rfl
    have hp : D.π (i x) = D.π x := (hw.down _).trans (midMove_zero _ _)
    change i x = D.j (l x.val.1) * x
    calc
      i x = D.j (D.z (i x)) * D.s (D.π (i x)) := (D.split _).symm
      _ = _ := by rw [hz,hp,D.add,mul_assoc,D.split]
  · rintro ⟨l,rfl⟩
    refine ⟨fun x => l x.2,⟨fun x => ?_,fun x => ?_⟩,fun v => map_zero l⟩
    · change D.π (D.j (l x.val.1) * x) = _
      rw [map_mul,D.ker,one_mul,midMove_zero]
    · change D.z (D.j (l x.val.1) * x) = D.z x + l x.val.1
      rw [D.coord,add_comm]

theorem Marked.unique (hi : Marked A g i a b) (hj : Marked A g i c f) :
    a = c ∧ b = f := by
  obtain ⟨w,hw,hb⟩ := hi
  obtain ⟨v,hv,hf⟩ := hj
  let D := parent A g
  constructor
  · apply LinearMap.ext
    intro x
    let y : Twist A.s := (0,x)
    have he := (hw.down (D.s y)).symm.trans (hv.down _)
    rw [D.sec] at he
    exact add_left_cancel (show (0 : Vec e) + a x = 0 + c x from congrArg Prod.fst he)
  · apply LinearMap.ext
    intro x
    have he := (hw.coord (D.s (firstFactor A.s x))).symm.trans (hv.coord _)
    rw [D.sec,hb,hf] at he
    exact add_left_cancel he

#print axioms Marked.trans
#print axioms marked_zero_iff
#print axioms Marked.unique

end Gruppen2048.Binary.Fourth.Layer
