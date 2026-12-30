module

public import Gruppen2048.LayerChartRest
public import Gruppen2048.LayerRapid
public import Gruppen2048.LayerSeedCheck

/-! Polynomprüfung der einzelnen homogenen Faktoren. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Probe
namespace ANF.Spec

variable (b : Spec d e h k) (c : Column d e h k)

def incTest (p q : Word d e) : Bool :=
  eqw (b.lower p q) (crossP c.rows p.2 q.2) &&
    eqw (b.upper (empty d e) p) (zero k) && eqw (b.upper p (empty d e)) (zero k)

structure ColumnTest (r : Next A k) : Prop where
  basic : b.incTest c (arg1 d e) (arg2 d e) = true
  low : b.lowTest (arg1 d e) (arg2 d e) (arg3 d e) = true
  high : b.highTest (arg1 d e) (arg2 d e) (arg3 d e) = true
  sq : ∀ (i : Fin (2^e)) j, let w := unpack e i.val
    carrierFibre (b.term r (firstFactor A.s w) (firstFactor A.s w)) j = c.sq w j
  ac : ∀ (i : Fin (2^d)) (u w : Fin (2^e)) j,
    let a : Twist A.s := (unpack e u.val, unpack d i.val)
    let t := firstFactor A.s (unpack e w.val)
    carrierFibre (b.term r a t) j + carrierFibre (b.term r t a) j =
      c.ac a.2 (unpack e w.val) j

variable {b c} (hb : b.Valid r) (ht : b.ColumnTest c r)

include hb ht in
theorem increment : Increment r c.val (b.term r) := by
  have hh := ht.basic
  simp only [incTest,Bool.and_eq_true] at hh
  obtain ⟨⟨he,h1⟩,h2⟩ := hh
  have hp (x y : Twist A.s) : carrierProj r.T (b.term r x y) = bil c.val.1 x.2 y.2 := by
    obtain ⟨v,hx,hy,_⟩ := inputs x y 1
    have hu := read_eq v he
    have hx' : read v (arg1 d e).2 = x.2 := congrArg Prod.snd hx
    have hy' : read v (arg2 d e).2 = y.2 := congrArg Prod.snd hy
    rw [hb.low_eq,read_cross,hx,hy,hx',hy',← c.eval] at hu
    exact hu
  have hz (x : Twist A.s) (w : Vec e) :
      carrierBase (b.term r x (firstFactor A.s w)) = 0 ∧
        carrierBase (b.term r (firstFactor A.s w) x) = 0 := by
    have hw : (firstFactor A.s w).2 = 0 := rfl
    constructor
    · exact (hp _ _).trans (by simp [hw,bil])
    · exact (hp _ _).trans (by simp [hw,bil])
  have hn (x : Twist A.s) : b.term r 1 x = 0 ∧ b.term r x 1 = 0 := by
    obtain ⟨v,hx,_,_⟩ := inputs x 1 1
    have h0 : word A.s v (empty d e) = 1 := rfl
    have ha := read_eq v h1
    have hd := read_eq v h2
    simp only [hb.high_eq,h0,hx,read_zero] at ha hd
    exact ⟨carrier_ext (hz x 0).2 ha,carrier_ext (hz x 0).1 hd⟩
  refine ⟨⟨fun x => (hn x).1,fun x => (hn x).2⟩,?_,hp,?_,?_⟩
  · intro x y z
    obtain ⟨v,hx,hy,hz'⟩ := inputs x y z
    have hl := read_eq v ht.low
    have hu := read_eq v ht.high
    have hv : read v (arg1 d e).2 = x.2 := congrArg Prod.snd hx
    simp only [read_plus,hb.sum_eq,hb.C_eq,hb.low_eq,hb.mul_eq,hv,hx,hy,hz'] at hl hu
    rw [diff,sub_sub,sub_eq_iff_eq_add]
    apply carrier_ext
    · rw [carrierBase_add,carrierBase_add,carrierBase_add,carrierInc_apply,carrierBase_pair,zero_add]
      exact hl
    · rw [carrierFibre_add (carrierInc r.T _),carrierInc_apply,carrierBase_pair,
        carrierFibre_pair,carrierTwist_zero_left,add_zero]
      exact hu
  · intro w
    obtain ⟨i,rfl⟩ := (unpack_bijective e).2 w
    exact carrier_ext (hz _ _).1 (funext (ht.sq i))
  · rintro ⟨u,x⟩ w
    obtain ⟨i,rfl⟩ := (unpack_bijective d).2 x
    obtain ⟨a,rfl⟩ := (unpack_bijective e).2 u
    obtain ⟨z,rfl⟩ := (unpack_bijective e).2 w
    rw [sub_eq_iff_eq_add]
    apply carrier_ext
    · rw [carrierBase_add,carrierInc_apply,carrierBase_pair,zero_add]
      exact (hz _ _).1.trans (hz _ _).2.symm
    · rw [carrierFibre_add,carrierInc_apply,carrierFibre_pair,carrierBase_pair,
        carrierTwist_zero_left,add_zero]
      have h := funext (ht.ac i a z)
      exact (sub_eq_iff_eq_add.mp (by rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]; exact h))

end ANF.Spec

variable {n : ℕ}

def sumSheets : {n : ℕ} → (Fin n → Sheet r) → Vec n → Sheet r
  | 0, _, _ => 0
  | _+1, f, x => (if x 0 = 0 then 0 else f 0) + sumSheets (Fin.tail f) (Fin.tail x)

theorem sumSheets_inc (cs : Fin n → Column d e h k) (f : Fin n → Sheet r)
    (hf : ∀ i, Increment r (cs i).val (f i)) (x : Vec n) :
    Increment r (frees cs x) (sumSheets f x) := by
  induction n with
  | zero =>
    simp only [frees,← linSum_eq,linSum,sumSheets]
    exact Increment.nil _
  | succ n ih =>
    rw [frees,← linSum_eq,linSum,sumSheets,linSum_eq]
    refine Increment.plus ?_ (ih (Fin.tail cs) (Fin.tail f) (fun i => hf _) _)
    rcases scalar_cases (x 0) with h0|h0
    · rw [h0,zero_smul,if_pos rfl]
      exact Increment.nil _
    · rw [h0,one_smul,if_neg one_ne_zero]
      exact hf 0

#print axioms ANF.Spec.increment
#print axioms sumSheets_inc

end Gruppen2048.Binary.Fourth.Layer
