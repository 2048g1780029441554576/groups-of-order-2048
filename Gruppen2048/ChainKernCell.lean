module

public import Gruppen2048.ChainKernFull

/-! # Eine Zelle: alle Codes zu einer Karte (y,c) -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC Gruppen2048.PC.Mark
open Gruppen2048.Flat.Mask (slot Word act edge Orbits)
open Gruppen2048.Flat.S (X D Bits valQ form field mon Pos)

/-! ### Das Wachstum steht an einem Bit der Maske -/

section rise

variable {H : Type} [Group H] {j : H → H → F}

/-- Vertauschungszeichen mit einem zentralen Element. -/
theorem cross_mul (l : Law H j) {t : H} (ht : ∀ u, t*u = u*t) (u v : H) :
    j t (u*v) + j (u*v) t = (j t u + j u t) + (j t v + j v t) := by
  have h1 := l.2.2 t u v
  have h2 := l.2.2 u t v
  have h3 := l.2.2 u v t
  rw [ht u] at h1
  rw [← ht v] at h3
  linear_combination -h1 + h2 + h3 + (j u (t*v) - j u t - j u v) * (by decide : (2:F) = 0)

theorem cross_ext {l : Law H j} {t u : H} (ht : t*u = u*t) (T U : Ext H j l) (hT : T.x = t) (hU : U.x = u) :
    j t u + j u t = 0 ↔ U*T*U⁻¹ = T := by
  rw [mul_inv_eq_iff_eq_mul,← (CharTwo.add_eq_zero : j t u + j u t = 0 ↔ _).symm]
  constructor
  · intro h
    refine Ext.ext (by rw [Ext.mul_x,Ext.mul_x,hT,hU,ht]) ?_
    rw [Ext.mul_u,Ext.mul_u,hT,hU,h]; ring
  · intro h
    have := congrArg Ext.u h
    rw [Ext.mul_u,Ext.mul_u,hT,hU] at this
    linear_combination -this

end rise

/-- Relation „u konjugiert v“ in einer angehobenen Präsentation. -/
theorem phi_bits {G : Type} [Group G] {b : ℕ} {ws : List G} {z : G} (h : Relations (liftCode (rowsPhi 4) b) (ws ++ [z])) (hl : ws.length = 4) :
    ∃ w0 w1 w2 t, ws = [w0,w1,w2,t] ∧ w0*t*w0⁻¹ = (if b.testBit 3 then z*t else t) ∧ w1*t*w1⁻¹ = (if b.testBit 6 then z*t else t) ∧
      w2*t*w2⁻¹ = (if b.testBit 8 then z*t else t) := by
  match ws, hl with
  | [w0,w1,w2,t], _ =>
    refine ⟨w0,w1,w2,t,rfl,?_⟩
    obtain ⟨⟨⟨_,_,h2⟩,_,h1⟩,_,h0⟩ := h
    have e : ∀ (n k : ℕ), (b >>> n).testBit k = b.testBit (n+k) := fun n k => Nat.testBit_shiftRight ..
    simp only [rowsPhi,Extension.putRow,Extension.putImages,Extension.putWord,List.range_succ,List.range_zero,List.map_cons,List.map_nil,
      List.nil_append,List.append_eq,List.cons_append,List.length_cons,List.length_nil,List.cons.injEq,← Nat.shiftRight_add,e] at h0 h1 h2
    refine ⟨?_,?_,?_⟩
    · refine h0.2.2.1.trans ?_
      split <;> simp [word]
    · refine h1.2.1.trans ?_
      split <;> simp [word]
    · refine h2.1.trans ?_
      split <;> simp [word]

end Gruppen2048.Chain.Two
