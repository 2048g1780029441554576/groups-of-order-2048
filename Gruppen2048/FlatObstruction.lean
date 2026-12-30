module

public import Gruppen2048.FlatStrict

@[expose] public section

namespace Gruppen2048.Flat.Table

variable (t : Table)

def power (x : t.Code) : ℕ → t.Code
  | 0 => t.pack (0,0) 0
  | i+1 => t.prod (power x i) x

def apply3 (W R Z x : t.Code) : t.Code :=
  t.prod (t.prod (t.power W x.1.val) (t.power R x.2.1.val)) (t.power Z x.2.2.val)

def fails (W R Z w z : t.Code) : Bool :=
  decide (t.prod R (t.prod Z W) = t.prod W Z) &&
  decide (∀ i : Fin t.m, ∀ j k : Fin 4,
    let a : t.Code := (i,j,k)
    t.apply3 W R Z a = a →
    t.prod (t.apply3 W R Z Z) a = t.prod a z →
    t.prod (t.apply3 W R Z W) a ≠ t.prod a w)

instance (t : Table) : NeZero t.m := ⟨Nat.ne_of_gt t.pos⟩

def test3 (g l : Fin 2) : Bool :=
  (short g l).fails (1,2,0) (2,if g = 0 then 3 else 1,0) (1,0,3) (1,0,0) (0,0,1)

def test4 (k g e l : Fin 2) : Bool :=
  (long k g e l).fails (1,2,0) (if k = 0 then 4 else 0,1,0) (1,0,1) (1,0,0) (0,0,1)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem pilot : test3 0 0 = true := by decide +kernel

end Gruppen2048.Flat.Table
