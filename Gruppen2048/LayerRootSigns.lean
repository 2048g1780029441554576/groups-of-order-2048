module

public import Gruppen2048.LayerRootJoin

/-! Simultaneous zero counts for the lower and upper pairs of operators. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Orb

variable {d e h k m : ℕ}

def weight (q : Vec e) (u v : Vec h) : ℕ :=
  (if u = v then 1 else 0) +
  (if v = 0 then 512 + (if u = 0 then 512^2 else 0) + (if q = 0 then 512^3 else 0) else 0)

def sign (q : Vec d → Vec e) (A : Ops d m h) : ℕ :=
  ∑ x : Vec d, ∑ w : Vec m, weight (q x) (A.S w) (A.B x w)

def fast (q : Vec d → Vec e) (A : Ops d m h) : ℕ :=
  ((List.range (2^d)).map fun i => ((List.range (2^m)).map fun j =>
    let x := unpack d i
    let w := unpack m j
    let u := A.S w
    let v := A.B x w
    (if ∀ l, u l = v l then 1 else 0) +
    (if ∀ l, v l = 0 then 512 + (if ∀ l, u l = 0 then 512^2 else 0) +
        (if ∀ l, q x l = 0 then 512^3 else 0) else 0)).sum).sum

theorem sign_eq {q r : Vec d → Vec e} (A : Ops d m h) (he : ∀ x, q x = r x) :
    sign q A = fast r A := by
  rw [funext he,sign,unpack_sum]
  have hv (u v : Vec h) : u = v ↔ ∀ i, u i = v i := funext_iff
  have hz (u : Vec e) : u = 0 ↔ ∀ i, u i = 0 := funext_iff
  simp only [unpack_sum,weight,hv,hz,fast,Pi.zero_apply]

theorem same {A B : Ops d m h} {q r : Vec d → Vec e}
    {P : First d} {Q : First e} {Z : First m} {U : First h}
    (hq : ∀ x, Q (q x) = r (P x))
    (hs : ∀ w, U (A.S w) = B.S (Z w))
    (hb : ∀ x w, U (A.B x w) = B.B (P x) (Z w)) : sign q A = sign r B := by
  unfold sign
  rw [← P.toEquiv.sum_comp (fun x => ∑ w, weight (r x) (B.S w) (B.B x w))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Z.toEquiv.sum_comp (fun w => weight (r (P.toEquiv x)) (B.S w) (B.B (P.toEquiv x) w))]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ = weight (r (P x)) (B.S (Z w)) (B.B (P x) (Z w))
  rw [← hq,← hs,← hb]
  simp only [weight,U.injective.eq_iff,map_eq_zero_iff U U.injective,map_eq_zero_iff Q Q.injective]

def lowerSign (A : Datum d e h) := sign (quad A.s) (low A)
def upperSign (b : Frame d e h k) := sign (quad b.1.s) (high b)

theorem lower_move {A B : Datum d e h} {P : First d} {Q : First e} {Z : First h}
    (ha : A.Admits B (P,Q,Z)) : lowerSign A = lowerSign B :=
  same (P := P) (Q := Q) (Z := Q) (U := Z) ha.quad_eq ha.square_eq ha.action_eq

theorem upper_move {a b : Frame d e h k} {P : First d} (hl : Link a b P) :
    upperSign a = upperSign b := by
  obtain ⟨Q,Z,U,hg,ht,hc⟩ := hl
  exact same (P := P) (Q := Q) (Z := Z) (U := lin U) hg.quad_eq
    (fun z => congrArg Multiplicative.toAdd (ht z))
    (fun x z => congrArg Multiplicative.toAdd (hc x z))

#print axioms upper_move
#print axioms lower_move
#print axioms sign_eq

end Gruppen2048.Binary.Fourth.Layer.Root
