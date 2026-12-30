module

public import Gruppen2048.CubicFoldCubeSum

/-! Check large lists in sections and use the exact weighted sum for each gap. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Peel

variable {α : Type} {xs ys : List α} {i j : ℕ}

def Slice (xs ys : List α) (i j : ℕ) :=
  (xs.drop i).take j = (ys.drop i).take j

theorem Slice.join {h : ℕ} (a : Slice xs ys h i) (b : Slice xs ys (h+i) j) :
    Slice xs ys h (i+j) := by
  unfold Slice at *
  rw [List.take_add,List.take_add,List.drop_drop,List.drop_drop,a,b]

theorem Slice.done (a : Slice xs ys 0 i) (hx : xs.length ≤ i) (hy : ys.length ≤ i) :
    xs = ys := by
  simpa only [Slice,List.drop_zero,List.take_of_length_le hx,List.take_of_length_le hy] using a

def points (k : ℕ) :=
  (inputRows k).flatMap fun z => (List.range (2^k)).map fun x => (z.1,z.2,x)

noncomputable def terms (m i k : ℕ) (fs ws : Rows) (c : Cube) :=
  let a := (k+1)*m
  (points k).map fun z => z.2.1 *
    c.sum (a+i*m) (prepare (low a (rawWords m k fs z.1 z.2.2 ++ ws)))

theorem terms_eq (m i k : ℕ) (fs ws : Rows) (c : Cube) :
    (terms m i k fs ws c).sum = weightedSum m i k fs ws c := by
  have hm (xs : List ℕ) (f : ℕ → ℕ) (w : ℕ) :
      (xs.map (fun x => w * f x)).sum = w * (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  unfold terms points weightedSum batchSum
  dsimp only
  induction inputRows k with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [List.map_map]
    exact hm _ _ _

variable {d m k n : ℕ} {ps : Places} {gs us vs : Rows} {c : Cube}

noncomputable def samples (d m k : ℕ) (ps : Places) (gs us : Rows) :=
  sampleRows m us.length k ((tests d).length + m*(d+1))
    (checkAt d m ps (tests d) gs (coeffWords ps gs) us)

noncomputable def amounts (d m k : ℕ) (ps : Places) (gs us vs : Rows) (c : Cube) :=
  terms m us.length k (coeffWords ps gs) (slackList d m ps (coeffWords ps gs) vs) c

theorem count {vals : Rows} (hk : k ≠ 0)
    (hc : Certified us.length k (samples d m k ps gs us) c)
    (hv : amounts d m k ps gs us vs c = vals)
    (hn : vals.sum / (2^(k*us.length) * 2^k) / frames k k = n) :
    countBelow d m k ps (tests d) gs us vs = n := by
  unfold amounts at hv
  unfold samples at hc
  rw [countBelow,evalBelow,ite_eq_right hk,← weightedSum_eq hc,← terms_eq,hv,hn]

theorem gainAt {hi lo : ℕ}
    (h : countBelow d m (k+1) ps (tests d) gs us vs = hi)
    (l : countBelow d m k ps (tests d) gs us vs = lo)
    (hn : hi - lo = n) :
    gainBelow d m (k+1) ps (tests d) gs us vs = n := by
  rw [gainBelow,ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one,h,l,hn]

theorem step {a : Record} {rows : List Record}
    (h : gainBelow d m k ps (tests d) gs a.basis vs = n)
    (hc : (let prev := rows.filter (Record.smaller d a)
      Record.valid d gs vs a &&
        prev.length == properCount a.basis.length a.cols &&
        decide (prev.map (fun b => spanMask d b.basis)).Nodup &&
        (prev.map Record.amount).sum + a.amount == n) = true)
    (ht : Record.table d m k ps (tests d) gs vs rows = true) :
    Record.table d m k ps (tests d) gs vs (a :: rows) = true := by
  rw [Record.table,Bool.and_eq_true]
  refine ⟨?_,ht⟩
  unfold Record.step
  rw [h]
  exact hc

end Gruppen2048.Binary.Third.Pairing.Fold.Peel
