module
public import Gruppen2048.FlatVTreePilot

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
abbrev M := ℕ → ℕ → ℕ

def times (m : M) (x y : ℕ) := if x = 0 then y else if y = 0 then x else m x y

def pow (m : M) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => times m (pow m x n) x

structure FrameCode where
  B : ℕ
  T : ℕ
  Z : ℕ
  H : ℕ

def read (m : M) (g : FrameCode) (x : ℕ) :=
  let b := pow m g.B (x%8)
  let t := pow m g.T (x/8%4)
  let z := pow m g.Z (x%128/32)
  times m (times m (times m b t) z) (if 128 ≤ x then g.H else 0)

def bitAt (k : ℕ) (x : ℕ) := decide (k ≤ x)
def join (k a : ℕ) (b : Bool) := a + if b then k else 0

def up (k : ℕ) (m : M) (f : ℕ → ℕ) (q : ℕ) : M := fun x y =>
  let a := bitAt k x
  let b := bitAt k y
  let c := times m (x%k) (if a then f (y%k) else y%k)
  join k (if a && b then times m c q else c) (a ^^ b)

def over (k : ℕ) (m : M) (f : ℕ → ℕ) (d : ℕ) (x : ℕ) :=
  let a := f (x%k)
  if bitAt k x then times m a d + k else a

def table (i : L.I) (x y : ℕ) :=
  (L.mt i (x/16) >>> (7*(128*(x%16)+y)))%128

def base (i : Index) : M :=
  up 128 (table i.old) (fun x => if i.rho && x.testBit 0 then table i.old 4 x else x)
    (if i.eps then 4 else 0)

variable {i : Index}

def sigOf (x : Addr i) : FrameCode :=
  let g := actionImg i x
  ⟨num g.B,num g.T,num g.Z,num g.H⟩

def row (x : Addr i) := read (base i) (sigOf x)

def prod (v : Point) : M :=
  let s := v.s
  let d := s.data v.a 0
  let m := base s.i
  let m₁ := up 256 m (row s.x) (num d.r)
  let m₂ := up 512 m₁ (over 256 m (row s.y) (num d.d)) (num d.s)
  up 1024 m₂ (over 512 m₁ (over 256 m (row s.z) (num d.e)) (num d.f)) (num d.t)

def body (m : M) (i : Index) (g : FrameCode) : Prop :=
  let t := tbl i.old
  let w := pow m g.B 4
  let k := pow m g.B (4*t.κ)
  m g.B g.Z = m g.T (m g.Z g.B) ∧ m g.H g.Z = m g.Z g.H ∧
  m g.H g.H = (if i.eps then w else 0) ∧
  m g.H g.B = m (m (if i.rho then w else 0) g.B) g.H ∧
  pow m g.B 8 = 0 ∧ pow m g.T 4 = 0 ∧ m g.T g.B = m (m g.B k) g.T ∧
  m k g.T = m g.T k ∧ m g.Z g.B = m (m (pow m g.T 3) g.B) g.Z ∧
  m g.Z g.T = m (m (m (m (pow m g.T 3) (pow m g.B 2)) (pow m (pow m g.T 2) t.γ))
    (pow m w t.η)) g.Z ∧
  pow m g.Z 4 = m (pow m g.B t.last.1) (pow m g.T t.last.2) ∧
  w ≠ 0 ∧ g.H ≠ 0 ∧ g.H ≠ w

instance (m : M) (i : Index) (g : FrameCode) : Decidable (body m i g) := by
  unfold body;dsimp only;infer_instance

def push (m : M) (g : FrameCode) (x : ℕ) (a : Addr i) (r : i.N) : Prop :=
  let u := actionImg i a
  m x x = read m g (num r) ∧ m x g.B = m (read m g (num u.B)) x ∧
    m x g.Z = m (read m g (num u.Z)) x ∧ m x g.H = m (read m g (num u.H)) x
instance (m : M) (g : FrameCode) (x : ℕ) (a : Addr i) (r : i.N) :
    Decidable (push m g x a r) := by unfold push;infer_instance

def faces (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Prop :=
  let s := u.1.s
  let d := s.data u.1.a u.2
  let m := prod v
  let g := FrameCode.mk e.B t e.Z e.H
  body m s.i g ∧ push m g e.x s.x d.r ∧ push m g e.y s.y d.s ∧ push m g e.z s.z d.t ∧
    m e.y e.x = m (read m g (num d.d)) (m e.x e.y) ∧
    m e.z e.x = m (read m g (num d.e)) (m e.x e.z) ∧
    m e.z e.y = m (read m g (num d.f)) (m e.y e.z)

instance (u : Param) (v : Point) (e : ProofRow) (t : ℕ) : Decidable (faces u v e t) := by
  unfold faces;dsimp only;infer_instance
end Fast
end Gruppen2048.Flat.V
