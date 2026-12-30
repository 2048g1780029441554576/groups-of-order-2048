module

public import Gruppen2048.QuarticFlatBatch

/-! Concatenate independently checked rows to obtain the weighted sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

theorem evaluate_append (d m) (ps : Places) (xs ys) :
    evaluate d m ps (xs ++ ys) = evaluate d m ps xs + evaluate d m ps ys := by
  simp only [evaluate,List.map_append,List.sum_append]

theorem evaluate_jobs (d m) (ps : Places) (gs : List (List ℕ)) (ws : List ℕ) :
    evaluate d m ps (jobs d gs ws) =
      ((gs.zip ws).map (fun p => p.2 * mass d m ps p.1)).sum := by
  rw [jobs,evaluate,map_flatMap_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [List.map_map,mass,← List.sum_map_mul_left]
  rfl

def tailMass (i : ℕ) := evaluate 6 21 places6 (work.drop i)

theorem part {i n v : ℕ} (h : block i n = v) : tailMass i = v + tailMass (i+n) := by
  rw [← h,block,tailMass,tailMass,← List.drop_drop,← evaluate_append,List.take_append_drop]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem work_length : work.length = 234 := by decide +kernel

theorem done : tailMass 234 = 0 := by
  rw [tailMass,List.drop_eq_nil_of_le (le_of_eq work_length)]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Incidence
