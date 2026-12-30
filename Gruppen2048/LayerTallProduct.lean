module

public import Gruppen2048.LayerTallHigh

/-! Die Parität eines Produkts kann abschnittsweise berechnet werden. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF

theorem parity_times_append (x y z : Poly) :
    parityWord (times x (y ++ z)) = parityWord (times x y) ^^^ parityWord (times x z) := by
  induction x with
  | nil => simp [times,parityWord]
  | cons a x ih =>
    simp only [times,List.flatMap_cons,List.map_append,parity_append] at *
    rw [ih]
    simp only [Nat.xor_assoc]
    have swap (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
      rw [← Nat.xor_assoc,Nat.xor_comm a b,Nat.xor_assoc]
    congr 1
    exact swap _ _ _

theorem parity_cut (x y : Poly) (w : ℕ) {a b : ℕ}
    (ha : parityWord (times x (y.take w)) = a)
    (hb : parityWord (times x (y.drop w)) = b) : parityWord (times x y) = a ^^^ b := by
  rw [← ha,← hb,← parity_times_append,List.take_append_drop]

theorem times_single (p : Poly) : times p [0] = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change (x ||| 0) :: times p [0] = x :: p
    rw [Nat.or_zero,ih]

variable {d e : ℕ} (b : Spec d e 2 1) (p q s t : Word d e)

theorem transfer0 (h : b.T 0 = [[Sum.inr 0]]) :
    transfer b p q s t = times (b.lower p q 0) (b.lower s t 0) := by
  simp [transfer,gate,h,sub,prod,times_single]

theorem transfer1 (h : b.T 0 = [[Sum.inr 1]]) :
    transfer b p q s t = times (b.lower p q 1) (b.lower s t 1) := by
  simp [transfer,gate,h,sub,prod,times_single]

theorem transfer01 (h : b.T 0 = [[Sum.inr 0],[Sum.inr 1]]) :
    transfer b p q s t = times (b.lower p q 0) (b.lower s t 0) ++
      times (b.lower p q 1) (b.lower s t 1) := by
  simp [transfer,gate,h,sub,prod,times_single]

#print axioms parity_cut
#print axioms transfer01
end Gruppen2048.Binary.Fourth.Layer.ANF
