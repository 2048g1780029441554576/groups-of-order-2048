module

public import Gruppen2048.CubicFoldCube

/-! A certificate for the high coordinates is shared by all auxiliary matrices. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Peel

def Certified (i k : ℕ) (f : ℕ → ℕ × Rows) (c : Cube) :=
  (List.range (2^(i*k))).map f = c.expand

def propose (i k : ℕ) (f : ℕ → ℕ × Rows) : Cube :=
  ⟨(f 0).1,(f 0).2,((List.range (i*k)).reverse.map fun j => (f (2^j)).2)⟩

noncomputable def sampleRows (m i k n : ℕ) (f : ℕ → ℕ → ℕ) (r : ℕ) :=
  residual ((k+1)*m) n (grid i m (midAt m k r f))

noncomputable def batchSum (m i k : ℕ) (fs ws as : Rows) (c : Cube) :=
  let a := (k+1)*m
  ((List.range (2^k)).map fun x =>
    c.sum (a+i*m) (prepare (low a (rawWords m k fs as x ++ ws)))).sum

theorem batchSum_eq {m i k n : ℕ} {f : ℕ → ℕ → ℕ} {c : Cube}
    (hc : Certified i k (sampleRows m i k n f) c) (fs ws as : Rows) :
    batchSum m i k fs ws as c = evalBatch m i k n fs ws as f := by
  rw [← quickBatch_eq,batchSum,quickBatch]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold Certified at hc
  rw [Cube.sum_eq,← hc,List.map_map]
  rfl

noncomputable def weightedSum (m i k : ℕ) (fs ws : Rows) (c : Cube) :=
  ((inputRows k).map fun z => z.2 * batchSum m i k fs ws z.1 c).sum

theorem weightedSum_eq {m i k n : ℕ} {f : ℕ → ℕ → ℕ} {c : Cube}
    (hc : Certified i k (sampleRows m i k n f) c) (fs ws : Rows) :
    weightedSum m i k fs ws c = evalWeighted m i k n fs ws f := by
  unfold weightedSum evalWeighted
  simp only [batchSum_eq hc]

end Gruppen2048.Binary.Third.Pairing.Fold.Peel
