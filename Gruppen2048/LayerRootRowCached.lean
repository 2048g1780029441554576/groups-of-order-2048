module

public import Gruppen2048.LayerRootRowExcerpt

/-! A single certificate suffices to specialize both sides of every comparison. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol.Motion

open Fast

variable {d e n h : ℕ} (b : Motion d e) (M : Mat) (g : Layout d) (B : Bank n)
    (a : Aff) (E : Excerpt n)

def atExcerpt (d e : ℕ) (v : Program) : F2 := fun p q =>
  mergedAt (E.pick B p.2 q.2) d e v p q

def cached (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && b.compactRel M B.D (atExcerpt B E d e w) (atExcerpt B E d e v) g h

variable {b M B a g E}

theorem atExcerpt_eq (hv : E.Valid B d e) (v : Program) :
    atExcerpt B E d e v = clipped B d e v := by
  funext p q
  have ht : E.pick B p.2 q.2 = B.trim (clearMask d e p.2 q.2) := by
    unfold Excerpt.pick
    by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
    · simp [clearMask,hp,hq,Excerpt.eqBank hv.both]
    · simp [clearMask,hp,hq,Excerpt.eqBank hv.left]
    · simp [clearMask,hp,hq,Excerpt.eqBank hv.right]
    · simp [hp,hq,clearMask,Bank.trim,trimCode]
  unfold atExcerpt clipped
  rw [ht]
  dsimp only
  split
  · next he => simp [he,Bank.trim,trimCode]
  · rfl

theorem cached_ok (hv : E.Valid B d e) (ht : b.cached M g B a E h = true) :
    b.check M g B a h = true := by
  apply checked (a:=a)
  simpa only [cached,shortCheck,atExcerpt_eq hv] using ht

#print axioms cached_ok
end Gruppen2048.Binary.Fourth.Layer.Symbol.Motion
