module
public import Gruppen2048.FlatSCode

/-! Die zu den Scherungen duale Wirkung auf den 15 Monomen. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open Binary Mask

def pullGate (g : Gate) (s : Pos → Bool) (k : Pos) : Bool :=
  if g.2 = k.val then s k ^^ s ⟨g.1%15,by omega⟩ else s k

def pullWord : Word → (Pos → Bool) → Pos → Bool
  | [], s => s
  | g::gs, s => pullGate g (pullWord gs s)

abbrev B5 := Fin 32
def bits5 (n : B5) (k : D) : Bool := n.val.testBit k.val
def mons (f : D → Bool) (k : Pos) := f (pair k).val.1 && f (pair k).val.2
def shearBits (i j : D) (f : D → Bool) (k : D) :=
  f k ^^ (if i = k then f j else false)

def pack5 (a b c d e : Bool) : B5 :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat)%32,by omega⟩

theorem packed (f : D → Bool) : bits5 (pack5 (f 0) (f 1) (f 2) (f 3) (f 4)) = f := by
  funext k
  fin_cases k <;> simp only [Fin.reduceFinMk] <;> generalize f 0 = a <;>
    generalize f 1 = b <;> generalize f 2 = c <;> generalize f 3 = d <;> generalize f 4 = e
  all_goals revert a b c d e; decide +kernel

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem bound_shear : ∀ i j : D, ∀ g ∈ shear 5 i.val j.val, g.1 < 15 ∧ g.2 < 15 := by
  decide +kernel

def TestShear (i : D) : Prop :=
  ∀ j : D, i ≠ j → ∀ n : B5, ∀ k : Pos,
    pullWord (shear 5 i.val j.val) (mons (bits5 n)) k = mons (shearBits i j (bits5 n)) k
instance (i : D) : Decidable (TestShear i) := by unfold TestShear; infer_instance

theorem test₀ : TestShear 0 := by decide +kernel

end Gruppen2048.Flat.S
