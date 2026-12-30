module

public import Gruppen2048.LayerRootRowBits

/-! Generator tests for starts with large upper polynomials. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF.Spec

open Third

variable {d e h k n : ℕ} {A : Datum d e h} {r : Next A k} {b : Spec d e h k}

def singleWire (i : Fin d) : Wires d := fun j => if i = j then [0] else []

theorem readSingle (x : Vec n) (i : Fin d) : read x (singleWire i) = unit i := by
  funext j
  unfold read singleWire unit
  split
  · exact ev_one x
  · rfl

def firstW (d : ℕ) (i : Fin e) : Word d e := (singleWire i,zero d)
def firstV (e : ℕ) (i : Fin d) : Word d e := (zero e,singleWire i)

structure ByGenerators (b : Spec d e h k) : Prop where
  basic : b.other (arg1 d e) (arg2 d e) = true
  low : b.lowTest (arg1 d e) (arg2 d e) (arg3 d e) = true
  w : ∀ i, b.linearHigh (firstW d i) (arg1 d e) (arg2 d e)
  v : ∀ i, b.linearHigh (firstV e i) (arg1 d e) (arg2 d e)

variable (hb : b.Valid r) (ht : b.ByGenerators)

include hb ht in
theorem generatorBasic (x : Twist A.s) (w : Vec e) :
    b.term r 1 x = 0 ∧ b.term r x 1 = 0 ∧
    projected r (b.term r) (firstFactor A.s w) (firstFactor A.s w) = A.S w ∧
    projected r (b.term r) x (firstFactor A.s w) -
      projected r (b.term r) (firstFactor A.s w) x = A.B x.2 w := by
  obtain ⟨z,hx,hy,_⟩ := inputs x (firstFactor A.s w) 1
  have hw : read z (arg2 d e).1 = w := congrArg Prod.fst hy
  have hp : word A.s z (pureW (arg2 d e)) = firstFactor A.s w := Prod.ext hw rfl
  have hv : read z (arg1 d e).2 = x.2 := congrArg Prod.snd hx
  have hz : word A.s z (empty d e) = 1 := rfl
  have h := ht.basic
  simp only [other,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  have hu := And.intro (And.intro (read_eq z h1) (read_eq z h3))
    (And.intro (And.intro (read_eq z h2) (read_eq z h4)) (And.intro (read_eq z h5) (read_eq z h6)))
  simp only [read_plus,hb.low_eq,hb.high_eq,hb.S_eq,hb.B_eq,hz,hx,hp,hv,hw,read_zero] at hu
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]
  exact ⟨carrier_ext hu.1.1 hu.1.2,carrier_ext hu.2.1.1 hu.2.1.2,hu.2.2⟩

include hb ht in
theorem generatorLow (x y z : Twist A.s) : diff (projected r (b.term r)) x y z = 0 := by
  obtain ⟨v,hx,hy,hz⟩ := inputs x y z
  have he := read_eq v ht.low
  simp only [read_plus,hb.low_eq,hb.mul_eq,hx,hy,hz] at he
  rw [diff,sub_sub,sub_eq_zero,he]

include hb ht in
theorem generatorLaw (p : Word d e) (x : Twist A.s)
    (hx : ∀ v : Vec ((d+e)+((d+e)+(d+e))), word A.s v p = x)
    (hg : b.linearHigh p (arg1 d e) (arg2 d e)) : LeftLaw r (b.term r) x := by
  intro y z
  obtain ⟨v,hy,hz,_⟩ := inputs y z 1
  have hv : read v p.2 = x.2 := congrArg Prod.snd (hx v)
  have he := read_same v hg
  simp only [read_plus,hb.sum_eq,hb.C_eq,hb.low_eq,hb.mul_eq,hv,hx,hy,hz] at he
  rw [diff,sub_sub,sub_eq_iff_eq_add]
  apply carrier_ext
  · rw [carrierBase_add,carrierBase_add,carrierBase_add,carrierInc_apply,carrierBase_pair,zero_add]
    have hl := generatorLow hb ht x y z
    rw [diff,sub_sub,sub_eq_zero] at hl
    exact hl
  · rw [carrierFibre_add (carrierInc r.T _),carrierInc_apply,carrierBase_pair,
      carrierFibre_pair,carrierTwist_zero_left,add_zero]
    exact he

include hb ht in
theorem allLeft (x : Twist A.s) : LeftLaw r (b.term r) x := by
  refine fromTwistUnits _ ?_ (leftLaw_mul (generatorLow hb ht)) ?_ ?_ x
  · intro y z
    have hu : (1 : Twist A.s).2 = 0 := rfl
    simp [diff,hu,(generatorBasic hb ht _ 0).1]
  · intro i
    exact generatorLaw hb ht (firstW d i) _ (fun v => Prod.ext (readSingle v i) rfl) (ht.w i)
  · intro i
    exact generatorLaw hb ht (firstV e i) _ (fun v => Prod.ext rfl (readSingle v i)) (ht.v i)

def startByGenerators (b : Spec d e h k) (hb : b.Valid r) (ht : b.ByGenerators) : Seed r where
  t := b.term r
  norm := ⟨fun x => (generatorBasic hb ht x 0).1,fun x => (generatorBasic hb ht x 0).2.1⟩
  lower := {
    left := fun x => by rw [projected,(generatorBasic hb ht x 0).1,map_zero]
    right := fun x => by rw [projected,(generatorBasic hb ht x 0).2.1,map_zero]
    law := generatorLow hb ht
    sq := fun w => (generatorBasic hb ht 1 w).2.2.1
    skew := fun x w => (generatorBasic hb ht x w).2.2.2 }
  law := allLeft hb ht

#print axioms startByGenerators
end Gruppen2048.Binary.Fourth.Layer.ANF.Spec
