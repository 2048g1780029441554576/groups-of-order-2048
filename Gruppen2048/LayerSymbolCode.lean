module

public import Gruppen2048.LayerSymbolSub
public import Gruppen2048.LayerSymbolFixed

/-! Exakte Gleichheit der projizierten Polynome mit den quadratischen Zählcodes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


variable {f l m : ℕ}

def applyCols : List Program → Program → Program
  | [], _ => []
  | v::vs,p => gate 0 p v ++ applyCols vs (down 1 p)

def quadratic : List (List ℕ) → Program → Program
  | [], _ => []
  | t::ts,p => gate 0 p (lmap (applyBits t) (down 1 p)) ++ quadratic ts (down 1 p)

theorem eval_cols (x : ℕ) (ps : List Program) (p : Program) :
    applyProg x (applyCols ps p) = applyBits (ps.map (applyProg x)) (applyProg x p) := by
  induction ps generalizing p with
  | nil => rfl
  | cons v ps ih =>
    rw [applyCols,eval_append,eval_gate,ih,eval_down,List.map_cons,applyBits]

theorem eval_quad (x : ℕ) (ts : List (List ℕ)) (p : Program) :
    applyProg x (quadratic ts p) = Fast.quad ts (applyProg x p) := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    rw [quadratic,eval_append,eval_gate,ih,eval_bits,eval_down,Fast.quad]

def codeTest (c : Eval.Code) (m f : ℕ) (q0 : Fin l → ℕ) (sl : Fin l → List ℕ)
    (a : Aff) (q : Program) (ts perm : List ℕ) :=
  let v := varsAt 0 f
  let w := varsAt f l
  let y := lit a.start ++ lmap (applyBits a.axes) v
  let tags := List.ofFn (fun j => lit (q0 j) ++ lmap (applyBits (sl j)) y)
  let u := lmap (applyBits perm) (cat f v w)
  same (bounded c.m (lmap (applyBits c.cols) u ++ quadratic c.rows u ++ lit c.b))
    (bounded m (lmap (applyBits ts) (applyCols tags w ++ sub y q)))

theorem split_low (i : Bits f) (j : Bits l) :
    applyProg (catBits f i.val j.val) (varsAt 0 f) = i.val := by
  rw [eval_varsAt,Nat.shiftRight_zero]
  have h : unpack f (catBits f i.val j.val) = unpack f i.val := by
    funext z; simp only [unpack,catBits_low _ _ z.isLt]
  exact ((unpack_eq _ _ _).mp h).trans (Nat.mod_eq_of_lt i.isLt)

theorem split_high (i : Bits f) (j : Bits l) :
    applyProg (catBits f i.val j.val) (varsAt f l) = j.val := by
  rw [eval_varsAt]
  have h : unpack l (catBits f i.val j.val >>> f) = unpack l j.val := by
    funext z; simp only [unpack,Nat.testBit_shiftRight,catBits_high]
  exact ((unpack_eq _ _ _).mp h).trans (Nat.mod_eq_of_lt j.isLt)

theorem code_ok {c : Eval.Code} {q0 : Fin l → ℕ} {sl : Fin l → List ℕ}
    {a : Aff} {q : Program} {ts perm : List ℕ}
    (ht : codeTest c m f q0 sl a q ts perm = true) (i : Bits f) (j : Bits l) :
    holds c (applyBits perm (catBits f i.val j.val)) = true ↔
      applyBits ts (applyBits (Table.tags q0 sl (a.fixed i.val)) j.val ^^^
        applyProg (a.fixed i.val) q) % 2^m = 0 := by
  unfold codeTest at ht
  have hh := same_ok (catBits f i.val j.val) ht
  simp only [eval_bounded,eval_append,eval_bits,eval_cat,eval_lit,eval_quad,eval_cols,eval_sub,
    split_low,split_high,List.map_ofFn,Function.comp_def] at hh
  rw [holds,decide_eq_true_eq,← xor_zero_iff,← Nat.xor_mod_two_pow]
  simpa only [Nat.xor_assoc,Aff.fixed,Table.tags] using
    (show _ ↔ _ from (congrArg (· = 0) hh).to_iff)

#print axioms code_ok
end Gruppen2048.Binary.Fourth.Layer.Symbol
