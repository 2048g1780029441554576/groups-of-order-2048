module

public import Gruppen2048.LayerThinMotion

/-! Drop contributions that vanish after substituting the two arguments. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Fast
variable {d e n : ℕ}

def contribute (T : List ℕ) (i : ℕ) (v : Program) (w tail : PairCode) :=
  if w.1.isEmpty && w.2.isEmpty then tail else add T (choose i v w) tail

theorem contribute_eq (T : List ℕ) (i : ℕ) (v : Program) (w tail : PairCode) :
    contribute T i v w tail = add T (choose i v w) tail := by
  unfold contribute
  split
  · next hw =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hw
    have hz : w = zero := Prod.ext (List.isEmpty_iff.mp hl) (List.isEmpty_iff.mp hr)
    rw [hz]
    simp [zero,add,choose,carry,useBit,both,times,lmap]
  · rfl

def sparseSum (d e : ℕ) (T : List ℕ) (p q : HWord) (v : Program) :
    {n : ℕ} → (Fin n → PairCode) → ℕ → PairCode
  | 0, _, _ => zero
  | _+1, f, i =>
    contribute T i v (run d e (f 0) p q) (sparseSum d e T p q v (Fin.tail f) (i+1))

theorem sparseSum_eq (T : List ℕ) (p q : HWord) (v : Program) (f : Fin n → PairCode) (i : ℕ) :
    sparseSum d e T p q v f i = accum d e T p q v f i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [sparseSum,contribute_eq,ih,accum]

def sparseAt (B : Bank n) (E : Excerpt n) (d e : ℕ) (v : Program) : F2 := fun p q =>
  let b := E.pick B p.2 q.2
  add b.D.T (mergedRun d e b.base p q) (sparseSum d e b.D.T p q v b.col 0)

theorem sparseAt_eq (B : Bank n) (E : Excerpt n) (v : Program) :
    sparseAt B E d e v = Motion.atExcerpt B E d e v := by
  funext p q
  simp only [sparseAt,sparseSum_eq,Motion.atExcerpt,mergedAt]

namespace Motion

variable {h : ℕ} (b : Motion d e) (M : Mat) (g : Layout d) (B : Bank n) (a : Aff) (E : Excerpt n)

def sparseTest (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && b.thinRel M B.D (sparseAt B E d e w) (sparseAt B E d e v) g h

variable {b M B a g E}

theorem sparse_ok (ht : b.sparseTest M g B a E h = true) : b.thin M g B a E h = true := by
  simpa only [sparseTest,sparseAt_eq,thin] using ht

#print axioms sparse_ok
end Motion
end Gruppen2048.Binary.Fourth.Layer.Symbol
