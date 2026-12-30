module
public import Gruppen2048.FlatLCert

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


open Binary Chain PC
open scoped commutatorElement
variable {i l : I} {d : ℕ} {G : Type} [Group G]

theorem uniq : ∀ i, ∀ h : K i, ∀ a b : U, a.val < dimN i → b.val < dimN i →
    h * act a w = act b w * h →
    h * act a z = act b z * h → a = b := by
  intro i h a b ha hb hw hz
  have hp : h.x.val.testBit 5 = false := by
    have hh : ∀ i, ∀ h : K i, ∀ a b, h * act a w = act b w * h → h.x.val.testBit 5 = false := by
      intro i
      fin_cases i <;> decide +kernel
    exact hh i h _ _ hw
  have he : ∀ i, ∀ x : K i, x.x.val.testBit 5 = false → x = phi ⟨below x%64,Nat.mod_lt _ (by decide)⟩ := by
    decide +kernel
  let k : Fin 64 := ⟨below h%64,by omega⟩
  have hk : phi k = h := (he i h hp).symm
  have hh := validLook i (rawTag i a) k
  dsimp only at hh
  rw [hk] at hh
  have h₁ : h*rawAct (rawTag i a) w*h⁻¹ = rawAct (rawTag i b) w := by
    change h * act a w * h⁻¹ = act b w
    rw [hw,mul_inv_cancel_right]
  have h₂ : h*rawAct (rawTag i a) z*h⁻¹ = rawAct (rawTag i b) z := by
    change h * act a z * h⁻¹ = act b z
    rw [hz,mul_inv_cancel_right]
  have ht := validLook i (rawTag i b) 0
  dsimp only at ht
  rw [show (phi 0 : K i) = 1 from rfl,one_mul,one_mul,inv_one,mul_one,mul_one] at ht
  rw [h₁,h₂,ht] at hh
  apply Fin.ext
  simpa [rawTag,ha,hb] using congrArg Fin.val hh.symm

end Gruppen2048.Flat.L
