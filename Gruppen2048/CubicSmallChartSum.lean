module

public import Gruppen2048.CubicSmallShape

/-! Read the packed entries in the same order as the echelon bases. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Packed Wide

variable {h t d e : ℕ} {s : Family d e}

def blocks (m : ℕ) (v : Vec h) : ℕ :=
  (List.ofFn v).foldr (fun x z => (if x = 1 then 1 else 0) + z * 2^m) 0

def Echelon.maskList (R : Echelon h t) (m : ℕ) : List ℕ :=
  List.ofFn fun a => blocks m (R.col a)

namespace Shape

theorem atColumn_eq (m x : ℕ) (cs : List ℕ) :
    atColumn m x cs = (cs.map (fun c => if atBit x c = 1 then (1 : F) else 0)).foldr
      (fun a z => (if a = 1 then 1 else 0) + z * 2^m) 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [atColumn, ih, List.map_cons, List.foldr_cons]
    have hb := atBit_le x c
    rcases (show atBit x c = 0 ∨ atBit x c = 1 by omega) with he | he <;> simp [he]

theorem patterns_length (m : ℕ) (L : List (Shape h t)) :
    (patterns m t (L.map chart)).length = t := by
  induction L with
  | nil => simp [patterns]
  | cons S L ih =>
    rw [List.map_cons, show S.chart = (S.q, List.ofFn fun a => List.ofFn (S.code a)) from rfl,
      patterns, List.length_zipWith, List.length_ofFn, ih, min_self]

theorem at_head (m : ℕ) (S : Shape h t) (L : List (Shape h t)) (x : Fin (2^S.q)) :
    (patterns m t ((S::L).map chart)).map (fun f => f x.val) =
      (S.echelon x).maskList m := by
  apply List.ext_getElem
  · rw [List.length_map, patterns_length, Echelon.maskList, List.length_ofFn]
  intro i hi _
  simp only [List.getElem_map, List.map_cons, chart, patterns, List.getElem_zipWith,
    List.getElem_ofFn, combine, ite_eq_left x.isLt, atColumn_eq, List.map_ofFn,
    Echelon.maskList, List.getElem_ofFn]
  rfl

theorem at_tail (m : ℕ) (S : Shape h t) (L : List (Shape h t)) (x : ℕ) :
    (patterns m t ((S::L).map chart)).map (fun f => f (2^S.q + x)) =
      (patterns m t (L.map chart)).map (fun f => f x) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, patterns_length, patterns_length]
  intro i hi _
  have hx : ¬2^S.q + x < 2^S.q := by omega
  simp only [List.getElem_map, List.map_cons, chart, patterns, List.getElem_zipWith,
    combine, hx, ite_false, Nat.add_sub_cancel_left]

theorem patterns_sum (m : ℕ) (L : List (Shape h t)) (w : List ℕ → ℕ) :
    (∑ i ∈ Finset.range (size (L.map chart)),
      w ((patterns m t (L.map chart)).map (fun f => f i))) =
      ((allRows L).map (fun R => w (R.maskList m))).sum := by
  induction L with
  | nil => simp [size, allRows]
  | cons S L ih =>
    rw [show size ((S::L).map chart) = 2^S.q + size (L.map chart) from rfl,
      Finset.sum_range_add, show allRows (S::L) = S.chartList ++ allRows L from rfl,
      List.map_append, List.sum_append, chartList, List.map_ofFn, List.sum_ofFn,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => congrArg w (at_head m S L x)
    · simp only [at_tail, ih]

theorem packed_sum {n m : ℕ} (L : List (Shape h t)) (cols : List (List ℕ))
    (hr : m*h ≤ n) (hl : cols.length ≤ n)
    (hb : ∀ ys ∈ cols, ∀ y ∈ ys, y < 2^m)
    (hs : size (L.map chart) * 2^cols.length < base n - 1) :
    batch n (size (L.map chart)) (m*h) (charts n m t (L.map chart)) cols =
      ((allRows L).map (fun R => linearValue (m*h) (cols.map (mix (R.maskList m))))).sum := by
  rw [batch_eq _ (charts_good L) _ hr hl hb hs]
  exact patterns_sum m L (fun ms => linearValue (m*h) (cols.map (mix ms)))

#print axioms packed_sum

end Shape

end Gruppen2048.Binary.Third.Small
