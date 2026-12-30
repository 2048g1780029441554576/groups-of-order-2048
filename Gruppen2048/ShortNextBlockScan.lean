module
public import Gruppen2048.ShortNextBlock

/-! Die 127 nichttrivialen Wirkungen auf zwei Hauptkoordinaten.
Die Bits 0 bis 2 gehören zur zweiten Spalte, 3 bis 5 zur ersten.
Bit 6 kennzeichnet die zyklische Hebung der ersten Spalte. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.PC.ShortNextBlock
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

structure Axis where
  beta : ℕ
  l₀ : ℕ
  l₁ : ℕ
  l₂ : ℕ
  mark : ℕ

def Axis.val (a : Axis) (i : ℕ) : ℕ :=
  (if i.testBit 3 then a.beta else 0) ^^^
  (if i.testBit 0 then a.l₀ else 0) ^^^
  (if i.testBit 1 then a.l₁ else 0) ^^^
  (if i.testBit 2 then a.l₂ else 0)

def cols (as : List Axis) (i : ℕ) : List Col :=
  (as.map fun a => (a.val (i >>> 3),a.mark,0)) ++
  (as.map fun a => (a.val (i &&& 7),0,a.mark))

def cutOf (k : ℕ) : Cut :=
  if k == 1 then .left else if k == 2 then .right else if k == 3 then .same else .line (k - 3)

/-- Im Bitfeld stehen die noch zu untersuchenden Parameter. Der Zeuge pro
ausscheidendem Parameter belegt nur, welcher Unterraum zu prüfen ist. -/
def scan (as : List Axis) (live tags : ℕ) : Bool :=
  (List.range 128).all fun i =>
    i == 0 || live.testBit i ||
    check (cutOf ((tags >>> (9*i)) &&& 511)) (as.length * 2) (cols as i)

theorem scan_sound {as : List Axis} {live tags : ℕ}
    (h : scan as live tags = true) {i : ℕ} (hi : i < 128) (hne : i ≠ 0)
    {x y : ℕ} (hs : Span (cols as i) (0,x,y)) (hx : x ≠ 0) (hy : y ≠ 0) (hd : x ≠ y) :
    live.testBit i = true := by
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  by_contra ht
  simp only [Bool.or_eq_true, beq_iff_eq, hne, ht, false_or] at hc
  rcases Cut.not_free (check_sound hc hs rfl) with h0 | h0 | h0
  · exact hx h0
  · exact hy h0
  · exact hd h0

#print axioms scan_sound
end Gruppen2048.PC.ShortNextBlock
