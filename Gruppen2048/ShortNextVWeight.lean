module
public import Gruppen2048.PcSquareApart

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
set_option maxRecDepth 65536

def shade (w x : ℕ) := (w >>> (6*x)) % 64

def weight (d : ℕ) (r : Code) (w x : ℕ) : ℕ :=
  8191 * shade w x + ((List.range (2^d)).map (fun y =>
    shade w y * shade w (y ^^^ x) + sameSq r y (y ^^^ x))).sum

/-- Für die Korrelation lässt sich die Farbe jeder Quadratfaser einmal
prüfen und anschließend in allen Summanden wiederverwenden. -/
theorem signature {d w n : ℕ} {r : Code}
    (hc : (List.range (2^d)).all (fun i => qColor d r i == shade w i) = true)
    (hw : ((List.range (2^d)).map (fun x => weight d r w x ^ 2)).sum = n) :
    qSignature d r = n := by
  have he : ∀ i < 2 ^ d, qColor d r i = shade w i :=
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr hi))
  have h : ∀ x < 2 ^ d, qWeight d r x = weight d r w x := by
    intro x hx
    unfold qWeight weight
    rw [he x hx]
    congr 2
    apply List.map_congr_left
    intro y hy
    have hy' := List.mem_range.mp hy
    rw [he y hy', he _ (Nat.xor_lt_two_pow hy' hx)]
  refine Eq.trans ?_ hw
  unfold qSignature
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [h x (List.mem_range.mp hx)]

#print axioms signature
end Gruppen2048.PC.ShortNextV
