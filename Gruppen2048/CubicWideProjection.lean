module

public import Gruppen2048.CubicWidePrefix
public import Gruppen2048.CubicWideChunks

/-! The seven planes are the quotients of the universal action by its
seven lines. We use kernels to test stability, without orbit weights. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

open Pairing Three

set_option maxHeartbeats 350000
set_option maxRecDepth 8192

def projCols : Fin 7 → List ℕ := ![[0,1,2],[1,0,2],[1,1,2],[1,2,0],[1,2,1],[1,2,2],[1,2,3]]

def cut (i : Fin 7) : Vec 3 →ₗ[F] Vec 2 :=
  (coordForm 0).smulRight (unpack 2 (projCols i)[0]!) +
  (coordForm 1).smulRight (unpack 2 (projCols i)[1]!) +
  (coordForm 2).smulRight (unpack 2 (projCols i)[2]!)

theorem cut_onto (i : Fin 7) : Function.Surjective (cut i) := by
  have hh : ∀ (i : Fin 7) (x : Fin 4), ∃ y : Fin 8, ∀ k, cut i (unpack 3 y) k =
      unpack 2 x k := by decide +kernel
  intro v
  obtain ⟨x,hx⟩ := (unpack_bijective 2).surjective v
  obtain ⟨y,hy⟩ := hh i x
  exact ⟨_,(funext hy).trans hx⟩

theorem cut_zero (i : Fin 7) : cut i (unpack 3 (i.val+1)) = 0 := by
  have hh : ∀ (i : Fin 7) k, cut i (unpack 3 (i.val+1)) k = 0 := by decide +kernel
  exact funext (hh i)

theorem cut_unique {i j : Fin 7} (h : cut j (unpack 3 (i.val+1)) = 0) : i = j := by
  have hh : ∀ i j : Fin 7, (∀ k, cut j (unpack 3 (i.val+1)) k = 0) → i = j := by
    decide +kernel
  exact hh i j (congrFun h)

end Gruppen2048.Binary.Third.Wide.Two
