module
public import Gruppen2048.FlatWParallel

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
def evalArg {α : Sort*} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (motive:=fun _ => α) (n+1) (f 0) f
theorem evalArg_eq {α : Sort*} (n : ℕ) (f : ℕ → α) : evalArg n f = f n := rfl
def saved (m : M) : M := fun x y => evalArg x (fun a => evalArg y (m a))
theorem saved_eq (m : M) : saved m = m := rfl

def qs (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Prop :=
  let s := u.1.s
  let d := s.data u.1.a u.2
  let m := saved (prod v)
  let g := FrameCode.mk e.B t e.Z e.H
  body m s.i g ∧ push m g e.x s.x d.r ∧ push m g e.y s.y d.s ∧ push m g e.z s.z d.t ∧
    m e.y e.x = m (read m g (num d.d)) (m e.x e.y) ∧
    m e.z e.x = m (read m g (num d.e)) (m e.x e.z) ∧
    m e.z e.y = m (read m g (num d.f)) (m e.y e.z)

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (qs u v e t) := by
  unfold qs;dsimp only;infer_instance

def quick (u : Param) (v : Point) (e : ProofRow) (t : ℕ) :=
  e.B < 2048 ∧ e.Z < 2048 ∧ e.H < 2048 ∧ t < 2048 ∧
  e.x < 2048 ∧ e.y < 2048 ∧ e.z < 2048 ∧
  e.Z.testBit 5 = true ∧ e.x.testBit 5 = false ∧ e.y.testBit 5 = false ∧ e.z.testBit 5 = false ∧
  indep e.cols.x e.cols.y e.cols.z ∧ qs u v e t

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (quick u v e t) := by
  unfold quick;infer_instance
theorem quick_eq (u : Param) (v : Point) (e : ProofRow) (t : ℕ) :
    quick u v e t = check u v e t := rfl
end Fast

namespace Forest.Simd
open Steps Planes
def small (c : Paint) (i x : ℕ) (w : Wish) :=
  parent x < count ∧ w.test (witness x) ∧
  Fast.quick (data.pt (parent x),shift x) (data.pt i) (witness x) (comm x) ∧
  agreesAt c i (parent x) (data.trans x unit)
instance (c : Paint) (i x : ℕ) (w : Wish) : Decidable (small c i x w) := by
  unfold small;infer_instance

def inspectRow (c : Paint) (i packet : ℕ) :=
  leaf c i ∧ Checklist (data.pt i).s (fun j => small c i (arrowAt packet j))
instance (c : Paint) (i packet : ℕ) : Decidable (inspectRow c i packet) := by
  unfold inspectRow;infer_instance

theorem confirm {c : Paint} {i : ℕ} (packet : ℕ) (h : inspectRow c i packet) : Tested c i :=
  ⟨packet,h⟩
#print axioms confirm
end Forest.Simd
end Gruppen2048.Flat.V
