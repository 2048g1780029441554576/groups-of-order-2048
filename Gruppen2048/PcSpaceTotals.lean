module

public import Gruppen2048.PcSpaceValues
public import Gruppen2048.PcSpaceProjectionBits

/-! Blockweise Berechnung der vier Summen für eine Schicht vom Rang drei. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

def totals (e : ℕ) (ms : List (List ℕ)) (a b c f : ℕ) : Prop :=
  (ms.map (valueThree (e+1))).sum = a ∧
  (ms.map (valueTwo (e+1))).sum = b ∧
  (ms.map (fun v => valueTwo e (shorten v))).sum = c ∧
  (ms.map (fun v => valueOne e (shorten v))).sum = f

instance (e : ℕ) (ms : List (List ℕ)) (a b c f : ℕ) : Decidable (totals e ms a b c f) := by
  unfold totals
  infer_instance

theorem totals.append {e : ℕ} {u v : List (List ℕ)} {a b c f a' b' c' f' : ℕ}
    (hu : totals e u a b c f) (hv : totals e v a' b' c' f') :
    totals e (u ++ v) (a+a') (b+b') (c+c') (f+f') := by
  simp only [totals, List.map_append, List.sum_append, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, and_self]

def countThree (n a b c f : ℕ) :=
  (a / (n * 168) - b / (n * 6)) - (c / (n * 6) - f / n)

end Gruppen2048.Binary.Space
