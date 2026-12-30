module
public import Gruppen2048.FlatWQuick

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
def stable (v : Point) : M :=
  let s := v.s
  let d := s.data v.a 0
  let m := saved (base s.i)
  let r (a : Addr s.i) := fun x => evalArg x (row a)
  let m₁ := saved (up 256 m (r s.x) (num d.r))
  let m₂ := saved (up 512 m₁ (over 256 m (r s.y) (num d.d)) (num d.s))
  saved (up 1024 m₂ (over 512 m₁ (over 256 m (r s.z) (num d.e)) (num d.f)) (num d.t))

theorem stable_eq (v : Point) : stable v = prod v := rfl
def qsDeep (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Prop :=
  let s := u.1.s
  let d := s.data u.1.a u.2
  let m := stable v
  let g := FrameCode.mk e.B t e.Z e.H
  body m s.i g ∧ push m g e.x s.x d.r ∧ push m g e.y s.y d.s ∧ push m g e.z s.z d.t ∧
    m e.y e.x = m (read m g (num d.d)) (m e.x e.y) ∧
    m e.z e.x = m (read m g (num d.e)) (m e.x e.z) ∧
    m e.z e.y = m (read m g (num d.f)) (m e.y e.z)

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (qsDeep u v e t) := by
  unfold qsDeep;dsimp only;infer_instance

def deep (u : Param) (v : Point) (e : ProofRow) (t : ℕ) :=
  e.B < 2048 ∧ e.Z < 2048 ∧ e.H < 2048 ∧ t < 2048 ∧
  e.x < 2048 ∧ e.y < 2048 ∧ e.z < 2048 ∧
  e.Z.testBit 5 = true ∧ e.x.testBit 5 = false ∧ e.y.testBit 5 = false ∧ e.z.testBit 5 = false ∧
  indep e.cols.x e.cols.y e.cols.z ∧ qsDeep u v e t

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (deep u v e t) := by
  unfold deep;infer_instance
theorem deep_eq (u : Param) (v : Point) (e : ProofRow) (t : ℕ) :
    deep u v e t = check u v e t := rfl
end Fast

namespace Forest.Simd
open Steps Planes
def deepStep (c : Paint) (i x : ℕ) (w : Wish) :=
  parent x < count ∧ w.test (witness x) ∧
  Fast.deep (data.pt (parent x),shift x) (data.pt i) (witness x) (comm x) ∧
  agreesAt c i (parent x) (data.trans x unit)
instance (c : Paint) (i x : ℕ) (w : Wish) : Decidable (deepStep c i x w) := by
  unfold deepStep;infer_instance

def inspectDeep (c : Paint) (i packet : ℕ) :=
  leaf c i ∧ Checklist (data.pt i).s (fun j => deepStep c i (arrowAt packet j))
instance (c : Paint) (i packet : ℕ) : Decidable (inspectDeep c i packet) := by
  unfold inspectDeep;infer_instance

theorem confirmDeep {c : Paint} {i : ℕ} (packet : ℕ) (h : inspectDeep c i packet) : Tested c i :=
  ⟨packet,h⟩
#print axioms confirmDeep
end Forest.Simd
end Gruppen2048.Flat.V
