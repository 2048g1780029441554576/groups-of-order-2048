module

public import Gruppen2048.CubicWideNumeric

/-! Small independent kernel computations for the rectangular block. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

def part (f : ℕ → ℕ) (s k : ℕ) : ℕ := ((List.range' s k).map f).sum

theorem join {f : ℕ → ℕ} {s k u v : ℕ} (h : part f s k = u) (g : part f (s+k) k = v) :
    part f s (k+k) = u+v := by
  rw [← h,← g,part,part,part,← List.range'_append_1,List.map_append,List.sum_append]

structure Entry where
  cs : List ℕ
  w : ℕ
  ws : List ℕ
  total : ℕ

def Entry.valid (r n : ℕ) (as : List ℕ) (x : Entry) : Prop :=
  GoodMatrix n x.cs ∧ boundedRank (r*n) (x.ws ++ shiftWords r n as x.cs) = r*n

def Entry.checked (r n : ℕ) (ms as zs : List ℕ) (x : Entry) : Prop :=
  subtotal r n 21 places6 ms as x.cs zs x.ws = x.total

def Entry.result (r n : ℕ) (x : Entry) : ℕ :=
  x.w * weight r n x.ws.length x.total

def Entry.key (x : Entry) := (x.cs,x.w)

theorem check_of_part {r n : ℕ} {ms as zs : List ℕ} {x : Entry}
    (h : part (sample r n 21 places6 ms as x.cs zs x.ws) 0 (2^x.ws.length) = x.total) :
    x.checked r n ms as zs := by
  rw [Entry.checked,subtotal,List.range_eq_range']
  exact h

end Gruppen2048.Binary.Third.Wide.Three
