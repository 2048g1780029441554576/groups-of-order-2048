module

public import Gruppen2048.LayerVariables

/-! Die als Polynome geprüften Identitäten reichen für einen echten
Startpunkt einschließlich beider Erzeugungsbedingungen des Rahmens. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF.Spec

open Third

variable {d e h k : ℕ} (b : Spec d e h k) {A : Datum d e h} {r : Next A k}

def lowTest (p q t : Word d e) : Bool :=
  eqw (plus (b.lower p q) (b.lower (b.mul p q) t))
    (plus (b.lower p (b.mul q t)) (b.lower q t))

def highTest (p q t : Word d e) : Bool :=
  eqw (b.upperSum p q (b.mul p q) t)
    (plus (gate b.C p.2 (b.lower q t)) (b.upperSum p (b.mul q t) q t))

def other (p q : Word d e) : Bool :=
  eqw (b.lower (empty d e) p) (zero h) && eqw (b.lower p (empty d e)) (zero h) &&
    eqw (b.upper (empty d e) p) (zero k) && eqw (b.upper p (empty d e)) (zero k) &&
    eqw (b.lower (pureW q) (pureW q)) (gate b.S (zero 0) q.1) &&
    eqw (plus (b.lower p (pureW q)) (b.lower (pureW q) p)) (gate b.B p.2 q.1)

structure Checked : Prop where
  basic : b.other (arg1 d e) (arg2 d e) = true
  low : b.lowTest (arg1 d e) (arg2 d e) (arg3 d e) = true
  high : b.highTest (arg1 d e) (arg2 d e) (arg3 d e) = true

variable {b} (hb : b.Valid r) (ht : b.Checked)

include hb ht in
theorem basic (x : Twist A.s) (w : Vec e) :
    b.term r 1 x = 0 ∧ b.term r x 1 = 0 ∧
    projected r (b.term r) (firstFactor A.s w) (firstFactor A.s w) = A.S w ∧
    projected r (b.term r) x (firstFactor A.s w) -
      projected r (b.term r) (firstFactor A.s w) x = A.B x.2 w := by
  obtain ⟨v,hx,hy,_⟩ := inputs x (firstFactor A.s w) 1
  have hw : read v (arg2 d e).1 = w := congrArg Prod.fst hy
  have hw' : word A.s v (pureW (arg2 d e)) = firstFactor A.s w := Prod.ext hw rfl
  have hv : read v (arg1 d e).2 = x.2 := congrArg Prod.snd hx
  have hz : word A.s v (empty d e) = 1 := rfl
  have h := ht.basic
  simp only [other,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  have u1 := read_eq v h1
  have u2 := read_eq v h2
  have u3 := read_eq v h3
  have u4 := read_eq v h4
  have u5 := read_eq v h5
  have u6 := read_eq v h6
  simp only [read_plus,hb.low_eq,hb.high_eq,hb.S_eq,hb.B_eq,hz,hx,hw',hv,hw,read_zero]
    at u1 u2 u3 u4 u5 u6
  refine ⟨carrier_ext u1 u3,carrier_ext u2 u4,u5,?_⟩
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]
  exact u6

include hb ht in
theorem associativity (x y z : Twist A.s) :
    diff (projected r (b.term r)) x y z = 0 ∧
    diff (b.term r) x y z = carrierInc r.T (r.C x.2 (projected r (b.term r) y z)) := by
  obtain ⟨v,hx,hy,hz⟩ := inputs x y z
  have hl := read_eq v ht.low
  have hu := read_eq v ht.high
  have hv : read v (arg1 d e).2 = x.2 := congrArg Prod.snd hx
  simp only [read_plus,hb.sum_eq,hb.C_eq,hb.low_eq,hb.mul_eq,hv,hx,hy,hz] at hl hu
  constructor
  · rw [diff,sub_sub,sub_eq_zero,hl]
  · rw [diff,sub_sub,sub_eq_iff_eq_add]
    apply carrier_ext
    · rw [carrierBase_add,carrierBase_add,carrierBase_add,carrierInc_apply,carrierBase_pair,zero_add]
      exact hl
    · rw [carrierFibre_add (carrierInc r.T _),carrierInc_apply,carrierBase_pair,
        carrierFibre_pair,carrierTwist_zero_left,add_zero]
      exact hu

def seed (b : Spec d e h k) (hb : b.Valid r) (ht : b.Checked) : Seed r where
  t := b.term r
  norm := ⟨fun x => (basic hb ht x 0).1,fun x => (basic hb ht x 0).2.1⟩
  lower := {
    left := fun x => by rw [projected,(basic hb ht x 0).1,map_zero]
    right := fun x => by rw [projected,(basic hb ht x 0).2.1,map_zero]
    law := fun x y z => (associativity hb ht x y z).1
    sq := fun w => (basic hb ht 1 w).2.2.1
    skew := fun x w => (basic hb ht x w).2.2.2 }
  law := fun x y z => (associativity hb ht x y z).2

#print axioms seed

end Gruppen2048.Binary.Fourth.Layer.ANF.Spec
