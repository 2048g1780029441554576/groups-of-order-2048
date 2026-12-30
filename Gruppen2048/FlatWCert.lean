module
public import Gruppen2048.FlatWModel
public import Gruppen2048.FlatWBody
public import Gruppen2048.FlatWFree

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
variable {u : Param} {v : Point} {e : ProofRow} {t : ℕ}

def check (u : Param) (v : Point) (e : ProofRow) (t : ℕ) :=
  e.B < 2048 ∧ e.Z < 2048 ∧ e.H < 2048 ∧ t < 2048 ∧
  e.x < 2048 ∧ e.y < 2048 ∧ e.z < 2048 ∧
  e.Z.testBit 5 = true ∧ e.x.testBit 5 = false ∧ e.y.testBit 5 = false ∧ e.z.testBit 5 = false ∧
  indep e.cols.x e.cols.y e.cols.z ∧ faces u v e t

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (check u v e t) := by
  unfold check;infer_instance

theorem decoded_odd {i : Index} (r : Triple i.N) (x : ℕ) :
    lowOdd r (decoded r x) = x.testBit 5 := by
  change ((x%256)%128).testBit 5 = _
  rw [show (x%256)%128 = x%128 from by omega]
  change (x%2^7).testBit 5 = _
  rw [Nat.testBit_mod_two_pow]
  simp

theorem certified (h : check u v e t) : e.check u (v,0) := by
  obtain ⟨hb,hz,hh,ht,hx,hy,hw,oa,ox,oy,ow,hf,ha⟩ := h
  let c := model v
  let g := e.images (v,0)
  let d := decoded (p v)
  have he : c.code (d e.B) = e.B := code_decode _ _ hb
  have he' : c.code (d e.Z) = e.Z := code_decode _ _ hz
  have he'' : c.code (d e.H) = e.H := code_decode _ _ hh
  have tx : c.code (d e.x) = e.x := code_decode _ _ hx
  have ty : c.code (d e.y) = e.y := code_decode _ _ hy
  have tw : c.code (d e.z) = e.z := code_decode _ _ hw
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha
  have h₇ : FrameCode.mk e.B t e.Z e.H =
      ⟨c.code g.B,c.code (d t),c.code g.Z,c.code g.H⟩ := by
    change _ = FrameCode.mk (c.code (d e.B)) (c.code (d t)) (c.code (d e.Z)) (c.code (d e.H))
    rw [he,he',he'',show c.code (d t) = t from code_decode _ _ ht]
  rw [h₇] at h₀
  obtain ⟨heT,hg,hS⟩ := body_ok c g (d t) h₀
  rw [heT] at h₇
  have heG : FrameCode.mk e.B t e.Z e.H = encode c g := h₇
  rw [heG,← tx] at h₁
  rw [heG,← ty] at h₂
  rw [heG,← tw] at h₃
  rw [heG,← tx,← ty] at h₄
  rw [heG,← tx,← tw] at h₅
  rw [heG,← ty,← tw] at h₆
  apply (inspect_iff (raw_good (v,0)) _ _ _ _).mpr
  refine ⟨hg,hS,?_,push_ok c g _ _ u.1.s.x hg rfl h₁,push_ok c g _ _ u.1.s.y hg rfl h₂,
    push_ok c g _ _ u.1.s.z hg rfl h₃,cross_ok c g _ _ _ h₄,cross_ok c g _ _ _ h₅,cross_ok c g _ _ _ h₆⟩
  exact free (raw_good (v,0)) (d e.Z) (d e.x) (d e.y) (d e.z)
    ((decoded_odd _ _).trans oa) ((decoded_odd _ _).trans ox)
    ((decoded_odd _ _).trans oy) ((decoded_odd _ _).trans ow) hf

theorem across (h : check u v e t) : Across u (v,0) e.cols := e.use (certified h)
end Fast

#print axioms Fast.across
end Gruppen2048.Flat.V
