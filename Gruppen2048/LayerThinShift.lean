module

public import Gruppen2048.LayerThinOrder

/-! Ordered generator variant of Shift.passed and rest_one. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast
open Third Third.Pairing Third.Support
variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

namespace Shift
variable (b : Shift) (M : Mat) (D : Deck) (t u : Function2) (g : Layout d)

def orderedTest (e h : ℕ) : Bool := decide (
  b.lW e 0 = (0,0) ∧
  (∀ (i : Fin e) (j : Fin (2^e)), b.lW e ((2^i.val) ^^^ j.val) =
    cadd D.T (cadd D.T (b.lW e (2^i.val)) (b.lW e j.val)) (b.ww M D t u h (2^i.val) j.val)) ∧
  (∀ (i : Fin d) (j : Fin e),
    cadd D.T (act M D i (b.lW e (2^j.val))) (b.mixed M D t u h i (2^j.val)) =
      b.reversed M D t u h i (2^j.val)) ∧
  (∀ i : Fin d, b.xx M D t u g h i i = b.lW e (D.crossAt i i)) ∧
  (∀ i j : Fin d, i < j →
    let v := D.crossAt i j ^^^ D.crossAt j i
    b.xx M D t u g h i j =
      cadd D.T (cadd D.T (b.lW e v) (b.xx M D t u g h j i)) (b.wx M D t u h v j i)))

variable {b M D t u} {a z : Sheet r} {c : Change r}
    (hd : D.Good r) (hs : b.Matches M c) (ht : Represents r a t) (hu : Represents r z u)

include hd hs ht hu in
theorem passedOrdered (ha : Legal r a) (hz : Legal r z) (he : b.orderedTest M D t u g e h = true) :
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
  refine Presentation.Law.orderedTests ?_ ?_ ?_ ?_ ?_
  · have hh := b.wmap (r:=r) 0
    rwa [unpack_zero,hl,pr_zero] at hh
  · intro i y
    rw [← pow_unit i]
    obtain ⟨j,rfl⟩ := (unpack_bijective e).2 y
    have hh := congrArg (pr r.T) (hw i j)
    rw [pr_add hd.ht,pr_add hd.ht,ww,gap_ok hd hs ht hu _ _ _ _ (hw' _) (hw' _),
      readW,readW,← b.wmap,← b.wmap,← b.wmap,unpack_xor] at hh
    simp only [law,Change.discrepancy,Presentation.Law.W,h1]
    exact hh
  · intro i j
    rw [← pow_unit j]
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

#print axioms passedOrdered
end Shift

def Bank.orderedChecks {n : ℕ} (B : Bank n) (g : Layout d) (M : Mat) (e h : ℕ) (b : Shift) :=
  b.liftTest M B.D h && b.orderedTest M B.D (B.start d e) (B.start d e) g e h

open Third.Support Start Probe

variable {n l m s t : ℕ} {M : Mat} {B : Bank n} {seed : Seed r}
  {v : Vec n → Sheet r} {g : Layout d} {b : Shift}

theorem restOrderedAt (hg : B.Good seed v)
    (hf : Fits M (1 : First d) (1 : First e) (1 : First h) (MulEquiv.refl (V k)))
    (he : B.orderedChecks g M e h b = true) (u : Params d e h k)
    (ha : ∀ i j, u.1 (unit i) j = unpack e b.a[i.val]! j)
    (hb : ∀ (i : Fin (2^e)) j, unpack h (b.lW e i.val).1 j = u.2.1 (unpack e i.val) j) :
    seed.start.Offset 0 u.1 u.2.1 (upper k g b.q) := by
  simp only [Bank.orderedChecks,Bool.and_eq_true] at he
  have hx (i) : midMove A.s u.1 (genH A.s i) =
      (unpack e b.a[i.val]!, (1 : First d) (unit i)) := by
    change ((0 : Vec e) + u.1 (unit i),unit i) = _
    rw [zero_add,funext (ha i)]
    rfl
  obtain ⟨c,hm,_,hz,hu,hj⟩ := Shift.realize hg.deck hf he.1 (j:=midMove A.s u.1)
    (fun _ => rfl) (midMove_fst _ _) hx (fun _ _ => rfl)
  obtain ⟨f,hw,hr⟩ := Shift.passedOrdered g hg.deck hm hg.base hg.base seed.legal seed.legal he.2
  refine seed.origin hj hz hu (fun x => ?_) hr
  obtain ⟨i,rfl⟩ := (unpack_bijective e).2 x
  rw [hw,b.wmap]
  exact funext (hb i)

#print axioms restOrderedAt
end Gruppen2048.Binary.Fourth.Layer.Fast
