module
public import Gruppen2048.FlatVSite
public import Gruppen2048.FlatVAnchor

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index}

structure Six (N : Type) where
  r : N
  s : N
  t : N
  d : N
  e : N
  f : N

abbrev Form := Fin 64

def extra (i : Index) (a b : Bool) : i.N := ⟨if b then v else 1,a⟩

def vary (k : i.N) (a b : Form) (j : ℕ) := k * extra i (a.val.testBit j) (b.val.testBit j)

def Six.varyAll (u : Six i.N) (a b : Form) : Six i.N :=
  ⟨vary u.r a b 0,vary u.s a b 2,vary u.t a b 5,
    vary u.d a b 1,vary u.e a b 3,vary u.f a b 4⟩

def FreeH (i : Index) (a : Form) := i.rho = true → a = 0

instance (i : Index) (a : Form) : Decidable (FreeH i a) := by unfold FreeH;infer_instance

def Meets (x y : Addr i) (a b d : i.N) :=
  d * (actionImg i x).read d * a = (actionImg i y).read a ∧
  (actionImg i y).read d * d * (actionImg i x).read b = b

instance (x y : Addr i) (a b d : i.N) : Decidable (Meets x y a b d) := by
  unfold Meets;infer_instance

def Wide (xs : List i.N) :=
  (∃ k ∈ xs, Index.mark k = true) ∧ (∃ k ∈ xs, k.flag = true) ∧
  (∃ k ∈ xs, Index.mark k ≠ k.flag)

instance (xs : List i.N) : Decidable (Wide xs) := by unfold Wide;infer_instance

namespace Site
variable (s : Site)
def base : Six s.i.N := ⟨baseSq s.i s.x,baseSq s.i s.y,baseSq s.i s.z,
  anchor s.x s.y,anchor s.x s.z,anchor s.y s.z⟩

def data (a b : Form) := s.base.varyAll a b

def conn := Compatible s.x s.y ∧ Compatible s.x s.z ∧ Compatible s.y s.z
instance : Decidable s.conn := by unfold conn;infer_instance

def rels (u : Six s.i.N) := [u.r,u.s,u.t,u.d,u.e,u.f,
  (actionImg s.i s.x).Z*s.i.Z⁻¹,(actionImg s.i s.y).Z*s.i.Z⁻¹,(actionImg s.i s.z).Z*s.i.Z⁻¹]

def eligible (u : Six s.i.N) : Prop :=
  let α := (actionImg s.i s.x).read (i:=s.i)
  let β := (actionImg s.i s.y).read (i:=s.i)
  let γ := (actionImg s.i s.z).read (i:=s.i)
  α u.r = u.r ∧ β u.s = u.s ∧ γ u.t = u.t ∧
  Meets s.x s.y u.r u.s u.d ∧ Meets s.x s.z u.r u.t u.e ∧ Meets s.y s.z u.s u.t u.f ∧
  u.f * β u.e * u.d = γ u.d * u.e * α u.f ∧ Wide (s.rels u)

instance (u : Six s.i.N) : Decidable (s.eligible u) := by unfold eligible;dsimp only;infer_instance

def accepts (a : Form) := FreeH s.i a ∧ s.eligible (s.data a 0)
instance (a : Form) : Decidable (s.accepts a) := by unfold accepts;infer_instance

def Confirm (mask : ℕ) := s.conn ∧ ∀ a : Form, s.accepts a ↔ mask.testBit a.val = true
instance (m : ℕ) : Decidable (s.Confirm m) := by unfold Confirm;infer_instance

end Site

def actual (p : Triple i.N) : Six i.N := ⟨p.r.q,p.s.q,p.t.q,p.d,p.e,p.f⟩

theorem read_act (x : Addr i) (a : i.N) : (actionImg i x).read a = act x a := by
  rw [← act_view,Images.eval]

theorem val_Z (x : Addr i) : (actionImg i x).Z = act x i.Z := by rw [← act_view];rfl

theorem meets_iff (x y : Addr i) (a b d : i.N) : Meets x y a b d ↔
    d * act x d * a = act y a ∧ act y d * d * act x b = b := by simp only [Meets,read_act]

theorem Site.eligible_iff (s : Site) (u : Six s.i.N) : s.eligible u ↔
  act s.x u.r = u.r ∧ act s.y u.s = u.s ∧ act s.z u.t = u.t ∧
  Meets s.x s.y u.r u.s u.d ∧ Meets s.x s.z u.r u.t u.e ∧ Meets s.y s.z u.s u.t u.f ∧
  u.f * act s.y u.e * u.d = act s.z u.d * u.e * act s.x u.f ∧ Wide (s.rels u) := by
  simp only [eligible,read_act]
end Gruppen2048.Flat.V
