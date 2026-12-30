module

public import Gruppen2048.ChainManyTable

/-! # Waldprüfung mit ausgerechneten Zwischenwerten für beliebige Bewegungen -/

@[expose] public section

namespace Gruppen2048.Chain.Many

/-- Rechnet x aus, bevor es weitergereicht wird. -/
def hold (x : ℕ) (f : ℕ → ℕ) : ℕ := match x with
  | 0 => f 0
  | n+1 => f (n+1)

theorem hold_eq (x : ℕ) (f : ℕ → ℕ) : hold x f = f x := by cases x <;> rfl

def heldMask (mv : ℕ → ℕ → ℕ) : Forest.Tr → ℕ → ℕ
  | .nil, _ => 0
  | .node i c n, x => hold (mv i x) fun y => 2^y ||| (heldMask mv c y ||| heldMask mv n x)

theorem heldMask_eq (mv : ℕ → ℕ → ℕ) : ∀ (t : Forest.Tr) (x : ℕ), heldMask mv t x = Forest.mask mv t x
  | .nil, _ => rfl
  | .node i c n, x => by rw [heldMask,hold_eq,heldMask_eq mv c,heldMask_eq mv n]; rfl

def heldCheck (mv : ℕ → ℕ → ℕ) (M : ℕ) (ts : List (ℕ × Forest.Tr)) (Z : List ℕ) : Bool :=
  (ts.all fun r => Forest.below M r.2) && ((ts.map fun r => Forest.size r.2 + 1).sum == Z.length &&
    (ts.foldr (fun r a => (2^r.1 ||| heldMask mv r.2 r.1) ||| a) 0 == Forest.listMask Z))

theorem held_check {mv : ℕ → ℕ → ℕ} {M : ℕ} {ts : List (ℕ × Forest.Tr)} {Z : List ℕ} (h : heldCheck mv M ts Z = true) :
    Forest.check mv M ts Z = true := by
  rw [heldCheck] at h
  rw [Forest.check]
  simpa only [heldMask_eq] using h

end Gruppen2048.Chain.Many
