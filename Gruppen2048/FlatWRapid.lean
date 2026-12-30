module
public import Gruppen2048.FlatWBranch

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
def facets (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Prop :=
  let s := u.1.s
  let d := s.data u.1.a u.2
  let m := ultra v
  let g := FrameCode.mk e.B t e.Z e.H
  body m s.i g ∧ push m g e.x s.x d.r ∧ push m g e.y s.y d.s ∧ push m g e.z s.z d.t ∧
    m e.y e.x = m (read m g (num d.d)) (m e.x e.y) ∧
    m e.z e.x = m (read m g (num d.e)) (m e.x e.z) ∧
    m e.z e.y = m (read m g (num d.f)) (m e.y e.z)

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (facets u v e t) := by
  unfold facets;dsimp only;infer_instance

def rapid (u : Param) (v : Point) (e : ProofRow) (t : ℕ) :=
  e.B < 2048 ∧ e.Z < 2048 ∧ e.H < 2048 ∧ t < 2048 ∧
  e.x < 2048 ∧ e.y < 2048 ∧ e.z < 2048 ∧
  e.Z.testBit 5 = true ∧ e.x.testBit 5 = false ∧ e.y.testBit 5 = false ∧ e.z.testBit 5 = false ∧
  indep e.cols.x e.cols.y e.cols.z ∧ facets u v e t

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (rapid u v e t) := by
  unfold rapid;infer_instance
theorem rapid_eq (u : Param) (v : Point) (e : ProofRow) (t : ℕ) :
    rapid u v e t = check u v e t := by
  simp only [rapid,check,facets,ultra_eq,faces]
end Fast

namespace Forest.Simd
open Steps Planes Fast
def spoke (c : Paint) (i k : ℕ) (u : Form) (e : ProofRow) (t : ℕ) (w : Wish) :=
  k < count ∧ w.test e ∧ rapid (data.pt k,u) (data.pt i) e t ∧
  agreesAt c i k (move e.cols (data.pt k).s u unit)
instance (c : Paint) (i k : ℕ) (u : Form) (e : ProofRow) (t : ℕ) (w : Wish) :
    Decidable (spoke c i k u e t w) := by unfold spoke;infer_instance

def testSpoke (c : Paint) (i x : ℕ) (w : Wish) : Bool :=
  evalArg (parent x) fun k =>
  evalArg ((x >>> 37)%64) fun q =>
  evalArg (witness x).B fun b =>
  evalArg (witness x).Z fun z =>
  evalArg (witness x).H fun h =>
  evalArg (witness x).x fun r =>
  evalArg (witness x).y fun s =>
  evalArg (witness x).z fun u =>
  evalArg (comm x) fun t =>
  decide (spoke c i k (form q) ⟨b,z,h,r,s,u⟩ t w)

def sample (c : Paint) (i packet : ℕ) :=
  leaf c i ∧ Checklist (data.pt i).s (fun j w => testSpoke c i (arrowAt packet j) w = true)
instance (c : Paint) (i packet : ℕ) : Decidable (sample c i packet) := by unfold sample;infer_instance

theorem validate {c : Paint} {i : ℕ} (packet : ℕ) (h : sample c i packet) : Tested c i := by
  refine ⟨packet,h.1,h.2.map ?_⟩
  intro j w hw
  simp only [testSpoke,evalArg_eq,decide_eq_true_eq] at hw
  rw [show form ((arrowAt packet j >>> 37)%64) = shift (arrowAt packet j) by
    apply Fin.ext;exact Nat.mod_mod _ _] at hw
  unfold spoke at hw
  rw [rapid_eq] at hw
  exact hw

#print axioms validate
end Forest.Simd
end Gruppen2048.Flat.V
