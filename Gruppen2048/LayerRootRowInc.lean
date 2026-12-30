module

public import Gruppen2048.LayerIncCheck

/-! A symbolic test removes the redundant free middle coordinate in a column. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF.Spec

open Third Third.Pairing Probe

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} {b : Spec d e h k} {c : Column d e h k}

def middleTest (b : Spec d e h k) (p q : Word d e) :=
  let v : Word d e := (zero e,p.2)
  let t := pureW q
  eqw (plus (b.upper p t) (b.upper t p)) (plus (b.upper v t) (b.upper t v))

theorem columnMiddle (hb : b.Valid r)
    (ht : b.middleTest (arg1 d e) (arg2 d e) = true)
    (hi : ∀ (i : Fin (2^d)) (w : Fin (2^e)) j,
      let a : Twist A.s := (0,unpack d i.val)
      let t := firstFactor A.s (unpack e w.val)
      carrierFibre (b.term r a t) j + carrierFibre (b.term r t a) j =
        c.ac a.2 (unpack e w.val) j) :
    ∀ (i : Fin (2^d)) (u w : Fin (2^e)) j,
      let a : Twist A.s := (unpack e u.val, unpack d i.val)
      let t := firstFactor A.s (unpack e w.val)
      carrierFibre (b.term r a t) j + carrierFibre (b.term r t a) j =
        c.ac a.2 (unpack e w.val) j := by
  intro i u w j
  let a : Twist A.s := (unpack e u.val,unpack d i.val)
  let t := firstFactor A.s (unpack e w.val)
  obtain ⟨v,hx,hy,_⟩ := inputs a t 1
  have hw0 : read v (arg2 d e).1 = unpack e w.val := congrArg Prod.fst hy
  have hv0 : read v (arg1 d e).2 = unpack d i.val := congrArg Prod.snd hx
  have hw : word A.s v (pureW (arg2 d e)) = t := Prod.ext hw0 rfl
  have hv : word A.s v (zero e,(arg1 d e).2) = (0,unpack d i.val) :=
    Prod.ext rfl hv0
  have he := read_eq v ht
  simp only [read_plus,hb.high_eq,hx,hw,hv] at he
  exact (congrFun he j).trans (hi i w j)

#print axioms columnMiddle
end Gruppen2048.Binary.Fourth.Layer.ANF.Spec
