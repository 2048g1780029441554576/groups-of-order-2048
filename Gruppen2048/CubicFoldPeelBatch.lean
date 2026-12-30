module

public import Gruppen2048.CubicFoldPeel

/-! Separate the two independent eliminations in the auxiliary matrix sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Peel

def low (a : ℕ) (xs : List ℕ) := xs.map (· % 2^a)

noncomputable def prepare (xs : List ℕ) := pivots xs.length xs

noncomputable def residual (a n : ℕ) (xs : List ℕ) :=
  cut a xs.length (low (a+n) xs)

def score (b : ℕ) (ps : List ℕ) (v : ℕ × List ℕ) :=
  2 ^ (b - (v.1 + (ps.length + bitRank (v.2.map (project ps)))))

theorem score_eq (a b n : ℕ) (xs ys : List ℕ) :
    score b (prepare (low a xs)) (residual a n ys) =
      2 ^ (b - boundedRank (a+n) (xs.map (fun x => catBits a x 0) ++ ys)) := by
  have hh : (xs.map (fun x => catBits a x 0)).map (· % 2^(a+n)) = low a xs := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro x _
    simp only [Function.comp_apply,catBits,Nat.zero_shiftLeft,Nat.xor_zero]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt x (Nat.two_pow_pos a)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a n)))
  have hb : ∀ y ∈ low a xs, y < 2^a := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hl : (low (a+n) ys).length = ys.length := List.length_map _
  rw [boundedRank,List.map_append,hh,rank_perm List.perm_append_comm]
  change _ = 2 ^ (b - bitRank (low (a+n) ys ++ low a xs))
  rw [
    cut_ok hl hb,pivots_ok (xs := low a xs) rfl]
  rfl

noncomputable def quickPiece (m i k n : ℕ) (fs ws as : List ℕ) (f : ℕ → ℕ → ℕ) (x r : ℕ) :=
  let a := (k+1)*m
  score (a+i*m) (prepare (low a (rawWords m k fs as x ++ ws)))
    (residual a n (grid i m (midAt m k r f)))

theorem quickPiece_eq (m i k n : ℕ) (fs ws as : List ℕ) (f : ℕ → ℕ → ℕ) (x r : ℕ) :
    quickPiece m i k n fs ws as f x r = evalPiece m i k n fs ws as f x r :=
  score_eq _ _ _ _ _

noncomputable def quickBatch (m i k n : ℕ) (fs ws as : List ℕ) (f : ℕ → ℕ → ℕ) :=
  ((List.range (2^k)).map fun x =>
    ((List.range (2^(i*k))).map (quickPiece m i k n fs ws as f x)).sum).sum

theorem quickBatch_eq (m i k n : ℕ) (fs ws as : List ℕ) (f : ℕ → ℕ → ℕ) :
    quickBatch m i k n fs ws as f = evalBatch m i k n fs ws as f := by
  have he : quickPiece = evalPiece := by
    funext a b c e g h j l u v
    exact quickPiece_eq _ _ _ _ _ _ _ _ _ _
  rw [quickBatch,he,evalBatch]

end Gruppen2048.Binary.Third.Pairing.Fold.Peel
