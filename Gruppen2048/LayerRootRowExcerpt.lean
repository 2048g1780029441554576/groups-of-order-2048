module

public import Gruppen2048.LayerRootRowCheck

/-! Precompute the three restrictions shared by all relations of a frame. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

variable {n d e : ℕ}

structure Excerpt (n : ℕ) where
  left : Bank n
  right : Bank n
  both : Bank n

namespace Excerpt

def EqBank (B C : Bank n) := B.D = C.D ∧ B.base = C.base ∧ ∀ i, B.col i = C.col i

theorem eqBank {B C : Bank n} (h : EqBank B C) : B = C := by
  obtain ⟨hd,hb,hc⟩ := h
  cases B
  cases C
  congr
  exact funext hc

structure Valid (E : Excerpt n) (B : Bank n) (d e : ℕ) : Prop where
  left : EqBank E.left (B.trim (clearMask d e 0 1))
  right : EqBank E.right (B.trim (clearMask d e 1 0))
  both : EqBank E.both (B.trim (clearMask d e 0 0))

def pick (E : Excerpt n) (B : Bank n) (v w : ℕ) :=
  if v = 0 then if w = 0 then E.both else E.left
  else if w = 0 then E.right else B

variable {E : Excerpt n} {B : Bank n}

theorem agrees (hv : E.Valid B d e) (x y : RawWord) (u : ℕ) :
    (E.pick B x.2 y.2).atWord d e u x y = B.atWord d e u x y := by
  unfold pick
  by_cases hx : x.2 = 0 <;> by_cases hy : y.2 = 0
  · simpa only [clearMask,hx,hy,ite_true,eqBank hv.both] using B.trim_at d e u x y
  · simpa only [clearMask,hx,hy,ite_true,ite_false,eqBank hv.left,one_ne_zero] using B.trim_at d e u x y
  · simpa only [clearMask,hx,hy,ite_true,ite_false,eqBank hv.right,one_ne_zero] using B.trim_at d e u x y
  · simp only [hx,hy,ite_false]

def beginAt (E : Excerpt n) (B : Bank n) (d e : ℕ) : Function2 :=
  fun x y => (E.pick B x.2 y.2).start d e x y

theorem start (hv : E.Valid B d e) : B.start d e = E.beginAt B d e := by
  funext x y
  change _ = (E.pick B x.2 y.2).start d e x y
  unfold pick
  by_cases hx : x.2 = 0 <;> by_cases hy : y.2 = 0
  · simpa only [Bank.slim,clearMask,hx,hy,ite_true,eqBank hv.both] using
      congrFun (congrFun (B.start_slim d e) x) y
  · simpa only [Bank.slim,clearMask,hx,hy,ite_true,ite_false,eqBank hv.left,one_ne_zero] using
      congrFun (congrFun (B.start_slim d e) x) y
  · simpa only [Bank.slim,clearMask,hx,hy,ite_true,ite_false,eqBank hv.right,one_ne_zero] using
      congrFun (congrFun (B.start_slim d e) x) y
  · simp only [hx,hy,ite_false]

#print axioms start
#print axioms agrees
end Excerpt
end Gruppen2048.Binary.Fourth.Layer.Fast
