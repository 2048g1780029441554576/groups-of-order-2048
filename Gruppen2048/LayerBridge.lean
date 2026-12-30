module

public import Gruppen2048.LayerIdentity
public import Gruppen2048.LayerVerify
public import Gruppen2048.LayerReduce

/-! Gemeinsame Schnittstelle für volle und reduzierte Koeffizientensysteme.
Der Kern der abgetrennten linearen Spalten geht mit seiner wirklichen
Dimension in die Gleichung ein. Eine Injektivität wird nicht gefordert. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

private theorem scale_count (a b m r f n : ℕ) (h : 2^a * f = 2^b * n)
    (he : m+a = b+r) : f = 2^m * n / 2^r := by
  have hh : 2^m * n = 2^r * f := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^a by positivity)
    rw [← mul_assoc,← pow_add,add_comm a m,he,add_comm b r,pow_add,mul_assoc,
      ← h,← mul_assoc,← mul_assoc,mul_comm (2^a) (2^r)]
  rw [hh,Nat.mul_div_cancel_left _ (by positivity)]

namespace Start

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)

def Satisfies (p : o.Stable P × Rest r) := o.R P p.1 p.2 = o.L P p.1

structure Reduction (c : Eval.Code) where
  n : ℕ
  D : Vec n →ₗ[F] Output P
  g : Vec c.cols.length → Output P
  order : Vec n × Vec c.cols.length ≃ o.Stable P × Rest r
  linear : ∀ p, o.Satisfies P (order p) ↔ D p.1 = g p.2
  equations : ∀ x, Eval.Holds c x ↔ g x ∈ LinearMap.range D
  balance : c.m + Module.finrank F (Rest r) =
    Module.finrank F (Output P) + Module.finrank F (LinearMap.ker D) + c.r

theorem reduced_fixed {c : Eval.Code} (h : Eval.valid c = true) (w : o.Reduction P c) :
    Nat.card (MulAction.fixedBy (Points r) P) = Eval.value c := by
  let e : {p : Vec w.n × Vec c.cols.length // w.D p.1 = w.g p.2} ≃ {q // o.Satisfies P q} :=
    Equiv.subtypeEquiv w.order (fun p => (w.linear p).symm)
  let f : {x // Eval.Holds c x} ≃ {x // w.g x ∈ LinearMap.range w.D} :=
    Equiv.subtypeEquivRight w.equations
  have hh := o.canonical_fubini P
  change _ = _ * Nat.card {q // o.Satisfies P q} at hh
  rw [← Nat.card_congr e,strip_linear,← Nat.card_congr f,← mul_assoc,← pow_add] at hh
  rw [Eval.value_eq h]
  exact scale_count _ _ _ _ _ _ hh w.balance

theorem direct_fixed {c : Eval.Code} (h : Eval.valid c = true)
    (order : Vec c.cols.length ≃ o.Stable P × Rest r)
    (eqs : ∀ x, Eval.Holds c x ↔ o.Satisfies P (order x))
    (balance : c.m + Module.finrank F (Rest r) = Module.finrank F (Output P) + c.r) :
    Nat.card (MulAction.fixedBy (Points r) P) = Eval.value c := by
  let e : {x // Eval.Holds c x} ≃ {q // o.Satisfies P q} := Equiv.subtypeEquiv order eqs
  have hh := o.canonical_fubini P
  change _ = _ * Nat.card {q // o.Satisfies P q} at hh
  rw [← Nat.card_congr e] at hh
  rw [Eval.value_eq h]
  exact scale_count _ _ _ _ _ _ hh balance

#print axioms reduced_fixed
#print axioms direct_fixed

end Start
end Gruppen2048.Binary.Fourth.Layer
