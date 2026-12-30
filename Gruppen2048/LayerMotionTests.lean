module

public import Gruppen2048.LayerMotionLift

/-! Endliche Tests auf den Relationen der Erzeuger. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support

abbrev Layout (d : ℕ) := Fin d → Fin d → ℕ → ℕ

def upper (k : ℕ) (g : Layout d) (q : ℕ) (p : Pair d) :=
  unpack k (g p.val.1 p.val.2 q)

namespace Shift

variable (b : Shift) (M : Mat) (D : Deck) (t u : Function2) (g : Layout d)

def gap (h : ℕ) (a c p q : RawWord) := D.sub (u p q) (b.lift M h (t a c))

def ww (h i j : ℕ) := b.gap M D t u h (W i) (W j) (w M i) (w M j)

def mixed (h : ℕ) (i : Fin d) (j : ℕ) :=
  b.gap M D t u h (X i) (W j) (b.x M i) (w M j)

def reversed (h : ℕ) (i : Fin d) (j : ℕ) :=
  b.gap M D t u h (W j) (X i) (w M j) (b.x M i)

def xx (h : ℕ) (i j : Fin d) :=
  D.sub (u (b.x M i) (b.x M j))
    (b.lift M h (cadd D.T (t (X i) (X j)) (0,if i ≤ j then g i j b.q else 0)))

def wx (h v : ℕ) (i j : Fin d) :=
  b.gap M D t u h (W v) (D.mul (X i) (X j)) (w M v) (D.mul (b.x M i) (b.x M j))

def test (e h : ℕ) : Bool := decide (
  b.lW e 0 = (0,0) ∧
  (∀ i j : Fin (2^e), b.lW e (i.val ^^^ j.val) =
    cadd D.T (cadd D.T (b.lW e i.val) (b.lW e j.val)) (b.ww M D t u h i.val j.val)) ∧
  (∀ (i : Fin d) (j : Fin (2^e)),
    cadd D.T (act M D i (b.lW e j.val)) (b.mixed M D t u h i j.val) =
      b.reversed M D t u h i j.val) ∧
  (∀ i : Fin d, b.xx M D t u g h i i = b.lW e (D.crossAt i i)) ∧
  (∀ i j : Fin d, i ≠ j →
    let v := D.crossAt i j ^^^ D.crossAt j i
    b.xx M D t u g h i j =
      cadd D.T (cadd D.T (b.lW e v) (b.xx M D t u g h j i)) (b.wx M D t u h v j i)))

variable {b M D t u} {a z : Sheet r} {c : Change r}
    (hd : D.Good r) (hs : b.Matches M c) (ht : Represents r a t) (hu : Represents r z u)

include hd hs ht hu in
theorem gap_ok (x y p q : RawWord) (hx : readH A.s p = c.j (readH A.s x))
    (hy : readH A.s q = c.j (readH A.s y)) :
    pr r.T (b.gap M D t u h x y p q) =
      z (c.j (readH A.s x)) (c.j (readH A.s y)) - c.L (a (readH A.s x) (readH A.s y)) := by
  rw [gap,hd.sub,hu,hs.lift_eq,ht,hx,hy]

include hd hs ht hu in
theorem xx_ok (i j : Fin d) :
    pr r.T (b.xx M D t u g h i j) =
      z (c.j (genH A.s i)) (c.j (genH A.s j)) -
        c.L (bump r a (upper k g b.q) (genH A.s i) (genH A.s j)) := by
  rw [xx,hd.sub,hu,hs.lift_eq,pr_add hd.ht,ht,readX,readX,hs.x_eq,hs.x_eq,pr_inc,bump]
  have hb : bil (upper k g b.q) (genH A.s i).2 (genH A.s j).2 =
      unpack k (if i ≤ j then g i j b.q else 0) := by
    change bil _ (unit i) (unit j) = _
    split
    · next hij => rw [bil_unit_le _ _ _ hij]; rfl
    · next hij => rw [bil_unit_gt _ _ _ (lt_of_not_ge hij),unpack_zero]
  rw [hb]
  rfl

include hd hs ht hu in
theorem passed (ha : Legal r a) (hz : Legal r z) (he : b.test M D t u g e h = true) :
    ∃ f, (∀ w, f (firstFactor A.s w) = b.Wmap r w) ∧
      c.Rel (bump r a (upper k g b.q)) z f := by
  let hb := ha.bumped (upper k g b.q)
  let law := c.discrepancy _ _ hb.normal hz.normal hb.law hz.law
  suffices hh : law.Tests (b.Wmap r) from Presentation.Law.split hh
  obtain ⟨hl,hw,hm,hq,hv⟩ := of_decide_eq_true he
  have hw' (i) : readH A.s (w M i) = c.j (readH A.s (W i)) := by rw [readW,hs.w_eq]
  have hx' (i : Fin d) : readH A.s (b.x M i) = c.j (readH A.s (X i)) := by rw [readX,hs.x_eq]
  have hy (i j : Fin d) : readH A.s (D.mul (b.x M i) (b.x M j)) =
      c.j (readH A.s (D.mul (X i) (X j))) := by rw [hd.mul,hd.mul,hx',hx',map_mul]
  have h1 (x v) : bump r a (upper k g b.q) (firstFactor A.s x) v =
      a (firstFactor A.s x) v := by
    have hh : (firstFactor A.s x).2 = 0 := rfl
    simp [bump,hh,bil]
  have h2 (x v) : bump r a (upper k g b.q) v (firstFactor A.s x) =
      a v (firstFactor A.s x) := by
    have hh : (firstFactor A.s x).2 = 0 := rfl
    simp [bump,hh,bil]
  have hex (i j) : pr r.T (b.xx M D t u g h i j) = law.c (genH A.s i) (genH A.s j) :=
    xx_ok g hd hs ht hu i j
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := b.wmap (r:=r) 0
    rwa [unpack_zero,hl,pr_zero] at hh
  · intro x y
    obtain ⟨i,rfl⟩ := (unpack_bijective e).2 x
    obtain ⟨j,rfl⟩ := (unpack_bijective e).2 y
    have hh := congrArg (pr r.T) (hw i j)
    rw [pr_add hd.ht,pr_add hd.ht,ww,gap_ok hd hs ht hu _ _ _ _ (hw' _) (hw' _),
      readW,readW,← b.wmap,← b.wmap,← b.wmap,unpack_xor] at hh
    simp only [law,Change.discrepancy,Presentation.Law.W,h1]
    exact hh
  · intro i x
    obtain ⟨j,rfl⟩ := (unpack_bijective e).2 x
    have hh := congrArg (pr r.T) (hm i j)
    rw [pr_add hd.ht,mixed,reversed,gap_ok hd hs ht hu _ _ _ _ (hx' _) (hw' _),
      gap_ok hd hs ht hu _ _ _ _ (hw' _) (hx' _),readX,readW,act,pr_inc,hd.hc.apply,hs.p_eq] at hh
    simp only [law,Change.discrepancy,Presentation.Law.W,Presentation.Law.X,h1,h2,b.wmap]
    exact hh
  · intro i
    rw [← hd.crossAt,← hex,b.wmap,hq]
  · intro i j hij
    have hh := congrArg (pr r.T) (hv i j hij)
    rw [pr_add hd.ht,pr_add hd.ht,hex,hex,wx,gap_ok hd hs ht hu _ _ _ _ (hw' _) (hy _ _),
      readW,hd.mul,readX,readX,← b.wmap,unpack_xor,hd.crossAt,hd.crossAt] at hh
    simp only [law,Change.discrepancy,Presentation.Law.W,Presentation.Law.X,h1]
    exact hh

#print axioms passed

end Shift
end Gruppen2048.Binary.Fourth.Layer.Fast
