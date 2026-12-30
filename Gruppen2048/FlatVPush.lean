module
public import Gruppen2048.FlatVBundle

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

theorem even_tags (u : Addr i) :
    Index.half (act u i.b) = false ∧ Index.half (act u i.H) = false := by
  have hb : ∀ l k, Index.high (rawB l k) = false := by decide +kernel
  have hh : ∀ l k, Index.high (rawH l k) = false := by decide +kernel
  have h₁ : act u i.b = (actionImg i u).B := congrArg Images.B (act_view u)
  have h₂ : act u i.H = (actionImg i u).H := congrArg Images.H (act_view u)
  rw [h₁,h₂]
  exact ⟨hb _ _,hh _ _⟩

namespace Bil
variable (q : Bil p.M) (h : Valid p)

theorem push {x : p.M} {s : Step i.N} (hx : Stamp p.inc x s) (hm : Mild s)
    {u : Addr i} (hu : s.α = act u) (k : i.N) :
    q.move h x s * q.liftBase h h.tip k = q.liftBase h h.tip (s.α k) * q.move h x s := by
  suffices hh : OnThree i (fun a =>
      q.move h x s * q.liftBase h h.tip a = q.liftBase h h.tip (s.α a) * q.move h x s) by
    exact (on_three ((q.liftBase h h.tip).comp s.α) (q.liftBase h h.tip) (q.move h x s)
      ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩ k).symm
  have aux (a : i.N) (ha : Index.half a = false)
      (hb : Index.half (s.α a) = false ∧ Index.odd a = false ∨ a = i.Z) :
      q.move h x s * q.liftBase h h.tip a = q.liftBase h h.tip (s.α a) * q.move h x s := by
    have hc : q.liftBit a = false := by rw [liftBit,ha,Bool.false_and]
    rw [move,lift_base,lift_base,combine,combine,hx.push,h.toggle_inc,hm.odd,hc,
      (q.on_base h a x).2,(q.on_base h (s.α a) x).1,hm.odd]
    rcases hb with ⟨he,hf⟩|rfl
    · simp [hf,liftBit,he]
    simp only [Index.hz,Bool.false_xor,Bool.xor_false,Bool.false_and,Bool.true_and,Bool.and_true,correction]
    congr 1
    exact (by decide +kernel : ∀ a b c : Bool, a = ((a ^^ b ^^ c) ^^ c ^^ b)) _ _ _
  have ht : ∀ l, Index.high (w : K l) = false ∧ oddZ (w : K l) = false ∧
      Index.high (z : K l) = false := by decide +kernel
  refine ⟨aux _ (ht i.old).1 (.inl ⟨?_,(ht i.old).2.1⟩),
    aux _ (ht i.old).2.2 (.inr rfl),aux _ (Index.hi_zero i.old).1 (.inl ⟨?_,o1 i.old⟩)⟩
  · rw [hu];exact (even_tags u).1
  rw [hu];exact (even_tags u).2

theorem stamp {x : p.M} {s s' : Step i.N} (hx : Stamp p.inc x s) (hm : Mild s)
    {u : Addr i} (hu : s.α = act u) (hα : s'.α = s.α) (hs : s'.q = last s.q (q.squareBit x s)) :
    Stamp (q.liftBase h h.tip) (q.move h x s) s' :=
  ⟨by rw [hs];exact q.square h hx,fun k => by rw [hα];exact q.push h hx hm hu k⟩
end Bil
end Gruppen2048.Flat.V
