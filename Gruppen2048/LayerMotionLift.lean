module

public import Gruppen2048.LayerMotionDeck

/-! Koordinaten der vier linearen Abbildungen und der Korrekturen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support

structure Mat where
  P : List ℕ
  Q : List ℕ
  Z : List ℕ
  U : List ℕ

structure Shift where
  a : List ℕ
  l : List RawWord
  u : List ℕ
  q : ℕ

structure Fits (M : Mat) (P : First d) (Q : First e) (Z : First h) (U : V k ≃* V k) : Prop where
  hp : Table1 P.toLinearMap M.P
  hq : Table1 Q.toLinearMap M.Q
  hz : Table1 Z.toLinearMap M.Z
  hu : Table1 (lin U).toLinearMap M.U

namespace Shift

variable (b : Shift) (M : Mat) (D : Deck)

def x (i : Fin d) : RawWord := (b.a[i.val]!,M.P[i.val]!)
def w (v : ℕ) : RawWord := W (applyBits M.Q v)
def z (h : ℕ) (v : ℕ) := b.u[v % 2^h]!
def lW (e : ℕ) (v : ℕ) := b.l[v % 2^e]!
def lift (h : ℕ) (v : RawWord) : RawWord := (applyBits M.Z v.1,applyBits M.U v.2 ^^^ b.z h v.1)
def act (i : Fin d) (v : RawWord) : RawWord := (0,bil2 D.C M.P[i.val]! v.1)

noncomputable def Umap (h k : ℕ) (v : Vec h) := unpack k b.u[num v]!
noncomputable def Wmap (r : Next A k) (v : Vec e) := pr r.T b.l[num v]!

theorem wmap (v : ℕ) : b.Wmap r (unpack e v) = pr r.T (b.lW e v) := by
  rw [Wmap,num_unpack]; rfl

theorem umap (v : ℕ) : b.Umap h k (unpack h v) = unpack k (b.z h v) := by
  rw [Umap,num_unpack]; rfl

def liftTest (h : ℕ) : Bool :=
  decide (b.z h 0 = 0 ∧ ∀ x y : Fin (2^h),
    applyBits M.U (applyBits D.T (x.val &&& y.val)) ^^^ b.z h (x.val ^^^ y.val) =
      b.z h x.val ^^^ b.z h y.val ^^^ applyBits D.T (applyBits M.Z x.val &&& applyBits M.Z y.val))

variable {b M D} {P : First d} {Q : First e} {Z : First h} {U : V k ≃* V k}
    (hd : D.Good r) (hf : Fits M P Q Z U) (hl : b.liftTest M D h = true)

include hd hf hl in
theorem lift_ok : Change.LiftOK r.T Z U (b.Umap h k) := by
  obtain ⟨h0,hh⟩ := of_decide_eq_true hl
  constructor
  · have he := b.umap (h:=h) (k:=k) 0
    rwa [unpack_zero,h0,unpack_zero] at he
  · intro x y
    obtain ⟨i,rfl⟩ := (unpack_bijective h).2 x
    obtain ⟨j,rfl⟩ := (unpack_bijective h).2 y
    have he := congrArg (unpack k) (hh i j)
    simp only [unpack_xor,hf.hu.apply,hd.ht.apply,unpack_land,hf.hz.apply,← b.umap] at he
    exact he

structure Matches (b : Shift) (M : Mat) (c : Change r) : Prop where
  x_eq : ∀ i : Fin d, readH A.s (b.x M i) = c.j (genH A.s i)
  w_eq : ∀ v, readH A.s (w M v) = c.j (firstFactor A.s (unpack e v))
  lift_eq : ∀ v, pr r.T (b.lift M h v) = c.L (pr r.T v)
  p_eq : ∀ i : Fin d, unpack d M.P[i.val]! = c.P (unit i)

include hd hf hl in
theorem realize {j : Twist A.s ≃* Twist A.s} (hj : ∀ v, (j v).2 = P v.2)
    (hw : ∀ v, j (firstFactor A.s v) = firstFactor A.s (Q v))
    (hx : ∀ i, j (genH A.s i) = (unpack e b.a[i.val]!,P (unit i)))
    (hc : ∀ v z, lin U (r.C v z) = r.C (P v) (Z z)) :
    ∃ c : Change r, b.Matches M c ∧ c.P = P ∧ c.Z = Z ∧ c.U = U ∧ c.j = j := by
  refine ⟨Change.make hj hc (lift_ok hd hf hl),⟨?_,?_,?_,fun i => (hf.hp.eq i).symm⟩,rfl,rfl,rfl,rfl⟩
  · intro i
    change (unpack e b.a[i.val]!,unpack d M.P[i.val]!) = j _
    rw [hx,← hf.hp.eq]; rfl
  · intro v
    change readH A.s (W _) = j _
    rw [readW,hw,hf.hq.apply]; rfl
  · intro v
    change carrierPair r.T (unpack h (applyBits M.Z v.1))
      (unpack k (applyBits M.U v.2 ^^^ b.z h v.1)) =
      carrierPair r.T (Z (unpack h v.1)) (lin U (unpack k v.2) + b.Umap h k (unpack h v.1))
    rw [unpack_xor,hf.hz.apply,hf.hu.apply,b.umap]; rfl

#print axioms realize

end Shift
end Gruppen2048.Binary.Fourth.Layer.Fast
