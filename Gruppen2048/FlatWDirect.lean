module
public import Gruppen2048.FlatWRapid

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Forest.Simd
open Steps Planes Fast
def direct (c : Paint) (i k q b z h x y r t : ℕ) (w : Wish) :=
  let v := data.pt i
  let p := data.pt k
  let s := p.s
  let d := s.data p.a (form q)
  let m := ultra v
  let g := FrameCode.mk b t z h
  let cols := Columns.mk (ProofRow.bits z) (ProofRow.bits x) (ProofRow.bits y) (ProofRow.bits r)
  k < count ∧ w.test ⟨b,z,h,x,y,r⟩ ∧
  (b < 2048 ∧ z < 2048 ∧ h < 2048 ∧ t < 2048 ∧
  x < 2048 ∧ y < 2048 ∧ r < 2048 ∧
  z.testBit 5 = true ∧ x.testBit 5 = false ∧ y.testBit 5 = false ∧ r.testBit 5 = false ∧
  indep (ProofRow.bits x) (ProofRow.bits y) (ProofRow.bits r) ∧
  body m s.i g ∧ push m g x s.x d.r ∧ push m g y s.y d.s ∧ push m g r s.z d.t ∧
    m y x = m (read m g (num d.d)) (m x y) ∧
    m r x = m (read m g (num d.e)) (m x r) ∧
    m r y = m (read m g (num d.f)) (m y r)) ∧
  agreesAt c i k (move cols s (form q) unit)
instance (c : Paint) (i k q b z h x y r t : ℕ) (w : Wish) :
    Decidable (direct c i k q b z h x y r t w) := by unfold direct;dsimp only;infer_instance

def directly (c : Paint) (i x : ℕ) (w : Wish) : Bool :=
  evalArg (parent x) fun k =>
  evalArg ((x >>> 37)%64) fun q =>
  evalArg (witness x).B fun b =>
  evalArg (witness x).Z fun z =>
  evalArg (witness x).H fun h =>
  evalArg (witness x).x fun r =>
  evalArg (witness x).y fun s =>
  evalArg (witness x).z fun u =>
  evalArg (comm x) fun t =>
  decide (direct c i k q b z h r s u t w)

def go (c : Paint) (i packet : ℕ) :=
  leaf c i ∧ Checklist (data.pt i).s (fun j w => directly c i (arrowAt packet j) w = true)
instance (c : Paint) (i packet : ℕ) : Decidable (go c i packet) := by unfold go;infer_instance

theorem doneRow {c : Paint} {i : ℕ} (packet : ℕ) (h : go c i packet) : Tested c i := by
  refine ⟨packet,h.1,h.2.map ?_⟩
  intro j w hw
  simp only [directly,evalArg_eq,decide_eq_true_eq,direct,ultra_eq] at hw
  rw [show form ((arrowAt packet j >>> 37)%64) = shift (arrowAt packet j) by
    apply Fin.ext;exact Nat.mod_mod _ _] at hw
  exact hw

#print axioms doneRow
end Forest.Simd
end Gruppen2048.Flat.V
