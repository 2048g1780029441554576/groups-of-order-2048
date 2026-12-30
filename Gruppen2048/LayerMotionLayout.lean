module

public import Gruppen2048.LayerMotionBank
public import Gruppen2048.LayerGate0

/-! Koordinaten der oberen Spalten im Profil 5222. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast

def slot5 (i j : Fin 5) : ℕ :=
  if i = j then i.val else 5 + i.val * (9-i.val) / 2 + (j.val-i.val-1)

def layout : Layout 5 := fun i j q =>
  ((q >>> slot5 i j) &&& 1) ^^^ ((q >>> (slot5 i j + 14)) &&& 2)

def unpackTop (q : ℕ) := upper 2 layout q

theorem read_top (q : ℕ) (p : Pair 5) (i : Fin 2) :
    unpackTop q p i = if q.testBit (slot5 p.val.1 p.val.2 + i.val * 15) then 1 else 0 := by
  simp only [unpackTop,upper,layout,unpack,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_shiftRight]
  fin_cases i <;> simp [Nat.add_assoc,show Nat.testBit 1 1 = false by decide +kernel,
    show Nat.testBit 2 1 = true by decide +kernel]

theorem flat_top (q : ℕ) : F0.grid.flat (unpackTop q) = unpack 30 q := by
  have he : ∀ i : Fin 30, slot5 (F0.grid.slot i).1.val.1 (F0.grid.slot i).1.val.2 +
      (F0.grid.slot i).2.val * 15 = i.val := by decide +kernel
  funext i
  change unpackTop q (F0.grid.slot i).1 (F0.grid.slot i).2 = _
  rw [read_top,he]
  rfl

def identityMat : Mat := ⟨[1,2,4,8,16],[1,2],[1,2],[1,2]⟩

theorem identityFit : Fast.Fits identityMat (1 : First 5) (1 : First 2) (1 : First 2)
    (MulEquiv.refl (V 2)) := by
  constructor <;> refine ⟨rfl,fun i => ?_⟩ <;> funext j <;> revert i j <;> decide +kernel

#print axioms flat_top

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
