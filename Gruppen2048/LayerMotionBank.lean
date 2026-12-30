module

public import Gruppen2048.LayerMotionTests
public import Gruppen2048.LayerMotionProgram

/-! Gemeinsame Polynomdaten eines ganzen Rahmens. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support ANF

variable {n : ℕ}

def total (d e : ℕ) (T : List ℕ) (x y : RawWord) :
    {n : ℕ} → (Fin n → PairCode) → ℕ → RawWord
  | 0, _, _ => (0,0)
  | _+1, f, u =>
    let v := total d e T x y (Fin.tail f) (u >>> 1)
    if u.testBit 0 then cadd T (runCode d e (f 0) x y) v else v

theorem total_ok {T : List ℕ} (ht : Table1 r.T T) (x y : RawWord) (p : Fin n → PairCode)
    (f : Fin n → Sheet r) (hf : ∀ i, Represents r (f i) (runCode d e (p i))) (u : ℕ) :
    pr r.T (total d e T x y p u) =
      sumSheets f (unpack n u) (readH A.s x) (readH A.s y) := by
  induction n generalizing u with
  | zero => exact pr_zero r.T
  | succ n ih =>
    have he : Fin.tail (unpack (n+1) u) = unpack n (u >>> 1) := by
      funext i
      simp [Fin.tail,unpack,Nat.testBit_shiftRight,Nat.add_comm]
    have hi := ih (Fin.tail p) (Fin.tail f) (fun i => hf _) (u >>> 1)
    rw [sumSheets,he,total]
    dsimp only
    have hz : unpack (n+1) u 0 = if u.testBit 0 then 1 else 0 := rfl
    cases hv : u.testBit 0 <;> simp only [hz,hv,Bool.false_eq_true,↓reduceIte,one_ne_zero,
      zero_add,pr_add ht,hf 0 x y,hi,Pi.add_apply,Pi.zero_apply]

structure Bank (n : ℕ) where
  D : Deck
  base : PairCode
  col : Fin n → PairCode

namespace Bank

variable (B : Bank n) (s : Seed r) (v : Vec n → Sheet r)

def start (d e : ℕ) := runCode d e B.base

def atWord (d e u : ℕ) : Function2 := fun x y =>
  cadd B.D.T (B.start d e x y) (total d e B.D.T x y B.col u)

structure Good : Prop where
  deck : B.D.Good r
  base : Represents r s.t (B.start d e)
  point : ∀ u, Represents r (s.t + v (unpack n u)) (B.atWord d e u)

theorem good (hd : B.D.Good r) (b : Spec d e h k) (p : Fin n → Spec d e h k)
    (hb : s.t = b.term r) (hv : v = sumSheets (r:=r) (fun i => (p i).term r))
    (h0 : encode b = B.base) (hp : ∀ i, encode (p i) = B.col i) : B.Good s v := by
  have ha : Represents r s.t (B.start d e) := by rw [hb]; exact encoded b h0
  refine ⟨hd,ha,fun u x y => ?_⟩
  rw [atWord,pr_add hd.ht,ha,hv,total_ok hd.ht _ _ _ (fun i => (p i).term r)
    (fun i => encoded (p i) (hp i))]
  rfl

variable (g : Layout d) (M : Mat)

def checks (e h : ℕ) (x y : ℕ) (b : Shift) :=
  b.liftTest M B.D h && b.test M B.D (B.atWord d e x) (B.atWord d e y) g e h

def restChecks (e h : ℕ) (b : Shift) :=
  b.liftTest M B.D h && b.test M B.D (B.start d e) (B.start d e) g e h

variable {B s v g M} {P : First d} {Q : First e} {Z : First h} {U : V k ≃* V k}
    (hg : B.Good s v) (hf : Fits M P Q Z U) (ha : A.Admits A (P,Q,Z))
    (hc : ∀ x z, lin U (r.C x z) = r.C (P x) (Z z))
    {l : Vec n → Lower r} (hi : ∀ x, Increment r (l x).val (v x))

include hg hf ha hc hi in
theorem travel {x y : ℕ} {b : Shift} (ht : B.checks g M e h x y b = true) :
    ∃ (c : Change r) (f : Gauge r), c.P = P ∧
      c.Rel (bump r (s.t + v (unpack n x)) (upper k g b.q)) (s.t + v (unpack n y)) f := by
  simp only [checks,Bool.and_eq_true] at ht
  obtain ⟨hu,he⟩ := ht
  obtain ⟨j,hj,hw,hx⟩ := on_generators A.s P Q ha.quad_eq (fun i => unpack e b.a[i.val]!)
  obtain ⟨c,hm,hp,_⟩ := Shift.realize hg.deck hf hu hj hw hx hc
  have hleg (z) := s.legal.add (show Legal r (v z) from ⟨(hi z).norm,(hi z).law⟩)
  obtain ⟨f,_,hr⟩ := Shift.passed g hg.deck hm (hg.point x) (hg.point y) (hleg _) (hleg _) he
  exact ⟨c,f,hp,hr⟩

include hg hf ha hc hi in
theorem moving {x y : ℕ} {b : Shift} {p : Start.Sym r} (hp : P = p.val)
    (ht : B.checks g M e h x y b = true) :
    ∃ j w, p • s.start.classOf (l (unpack n x),j) = s.start.classOf (l (unpack n y),w) := by
  obtain ⟨_,_,he,hr⟩ := travel hg hf ha hc hi ht
  exact s.move (hi _) (hi _) (he.trans hp) hr

include hg hf ha hc hi in
theorem staying {x : ℕ} {b : Shift} {p : Start.Sym r} (hp : P = p.val)
    (ht : B.checks g M e h x x b = true) :
    ∃ j, p • s.start.classOf (l (unpack n x),j) =
      s.start.classOf (l (unpack n x),j+upper k g b.q) := by
  obtain ⟨_,_,he,hr⟩ := travel hg hf ha hc hi ht
  exact s.fixed (hi _) (he.trans hp) hr

#print axioms moving
#print axioms staying

end Bank
end Gruppen2048.Binary.Fourth.Layer.Fast
