module

public import Gruppen2048.LayerPeakBank
public import Gruppen2048.LayerSymbolTests

/-! Korrekturen der oberen Schicht in Wahrheitstafeln. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h : ℕ}


def corr (n h : ℕ) (p : Program) : Extra → Program
  | [] => []
  | (a,q)::l =>
    slice (mon (ones n) (fun i => if i < h then plane i p else 0) a a) (table n q) ++ corr n h p l

theorem corr_ok {x : ℕ} (hx : x < 2^n) (h : ℕ) (p : Program) (l : Extra) :
    val x (corr n h p l) = applyProg (val x p % 2^h) (Symbol.coeff x l) := by
  have hv : ∀ i, (if i < h then plane i p else 0).testBit x = (val x p % 2^h).testBit i := by
    intro i
    by_cases hi : i < h <;> simp [hi,Nat.testBit_mod_two_pow]
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [corr,val_cat,val_slice,table_ok hx,ih]
    simp only [Symbol.coeff,List.map_cons,applyProg,mon_ok (oneBit hx) hv _ _ le_rfl]

def lift (n : ℕ) (b : Motion d e) (M : Mat) (h : ℕ) (p : PairCode) : PairCode :=
  (lmap (applyBits M.Z) p.1,lmap (applyBits M.U) p.2 ++ corr n h p.1 b.u)

theorem at_lift {x : ℕ} (hx : x < 2^n) (b : Motion d e) (M : Mat) (h : ℕ) (p : PairCode) :
    atX x (lift n b M h p) = (b.concrete h x).lift M h (atX x p) := by
  have hz := b.eval_correction x h (lit (val x p.1))
  rw [Motion.correction,eval_inject,eval_bounded,eval_lit] at hz
  simp only [atX,lift,Shift.lift,val_bits,val_cat,corr_ok hx,hz]

#print axioms at_lift
end Gruppen2048.Binary.Fourth.Layer.Peak
