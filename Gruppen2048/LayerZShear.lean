module

public import Gruppen2048.LayerMiddleRelation
public import Gruppen2048.LayerPeriods

/-! Geometrische Realisierung der Spalten aus Z → U. Die linearen
Parameter (S,B) des mittleren Systems werden gemeinsam verschoben,
der Parameter g bleibt gleich. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    {ω : Cubic d k} {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k}

theorem shift_pull (g : Pair d → Vec h) (a : Vec h →ₗ[F] Vec k)
    {f f' : Twist A.s → Twist A.s → Vec k} (hω : IsTri ω)
    (hf : MidInput A.s ω (S + a.comp A.S) (B + lastAction A a) f)
    (hf' : MidInput A.s ω S B f') :
    ∃ p : Pair d → Vec k, Exact (fun x y =>
      f ((parent A g).π x) ((parent A g).π y) -
      topAdd f' p ((parent A g).π x) ((parent A g).π y)) := by
  obtain ⟨p,hp⟩ := mid_unique hω hf (mid_shift A g hf' a)
  have hn : Normal (fun x y => f x y - topAdd f' p x y) := by
    have hz : (1 : Twist A.s).2 = 0 := rfl
    exact ⟨fun x => by simp [hf.left,hf'.left,topAdd,hz,bil],
      fun x => by simp [hf.right,hf'.right,topAdd,hz,bil]⟩
  refine ⟨p,(exact_inflation (parent A g) hn).mpr ⟨a,?_⟩⟩
  convert hp using 1
  funext x y
  simp only [topAdd]
  rw [← sub_neg_eq_add,neg_eq_of_add_eq_zero_left (twice (a _))]
  abel

namespace Start

noncomputable def bottom (r : Next A k) (x : Lower r) :=
  unpackMid A.s x.val.2.1 x.val.2.2
    (origin A.s (phi r.T r.C x.val.1) _ _ (phi_tri _ _ _)
      ((mem_equations _ _).mp x.property))

theorem bottom_input (x : Lower r) :
    MidInput A.s (phi r.T r.C x.val.1) x.val.2.1 x.val.2.2 (bottom r x) :=
  (origin_mid (phi_tri _ _ _) ((mem_equations _ _).mp x.property)).packed
    (fun _ _ => rfl) rfl

variable (o : Start r)

theorem shift_class (a : Vec h →ₗ[F] Vec k) (g : Pair d → Vec h)
    (hx : (g,S + a.comp A.S,B + lastAction A a) ∈ LinearMap.ker (equations r))
    (hy : (g,S,B) ∈ LinearMap.ker (equations r)) :
    ∃ p : Pair d → Vec k, o.classOf (⟨_,hx⟩,0) = o.classOf (⟨_,hy⟩,p) := by
  let x : Lower r := ⟨_,hx⟩
  let y : Lower r := ⟨_,hy⟩
  obtain ⟨p,hp⟩ := shift_pull (o.g+g) a (phi_tri r.T r.C g)
    (S := S) (B := B) (bottom_input x) (bottom_input y)
  refine ⟨p,(point_eq _ _).mpr ?_⟩
  refine exact_step (A := A) (g := o.g+g) (f := (o.raw (x,0)).val.2)
    (f' := (o.raw (y,p)).val.2) ?_
  rw [o.raw_eq (x,0),o.raw_eq (y,p)]
  convert hp using 1
  funext u v
  change (parent A (o.g+g)).pack _ _ _ (vary r o.t g (piece r (x,0))) u v -
    (parent A (o.g+g)).pack _ _ _ (vary r o.t g (piece r (y,p))) u v = _
  rw [o.pack_vary,o.pack_vary,add_sub_add_left_eq_sub]
  have hz : piece r (x,0) = bottom r x := by
    funext u v
    change topAdd (bottom r x) 0 u v = _
    simp [topAdd,bil]
  rw [hz]
  rfl

#print axioms shift_class

end Start
end Gruppen2048.Binary.Fourth.Layer
