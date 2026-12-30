module
public import Gruppen2048.FlatWStable

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
def branch (k : ℕ) (m : M) (f : ℕ → ℕ) (q : ℕ) : M := fun x y =>
  if x < k then
    if y < k then times m x y else times m x (y%k) + k
  else
    if y < k then times m (x%k) (f y) + k
    else times m (times m (x%k) (f (y%k))) q

theorem branch_eq (k : ℕ) (m : M) (f : ℕ → ℕ) (q : ℕ) : branch k m f q = up k m f q := by
  funext x y
  by_cases a : x < k <;> by_cases b : y < k <;>
    simp [up,branch,bitAt,join,a,b,← Nat.not_lt, Nat.mod_eq_of_lt]

def middle (k : ℕ) (m : M) (f : ℕ → ℕ) (d : ℕ) (x : ℕ) :=
  if x < k then f x else times m (f (x%k)) d + k

theorem middle_eq (k : ℕ) (m : M) (f : ℕ → ℕ) (d : ℕ) : middle k m f d = over k m f d := by
  funext x
  by_cases a : x < k <;> simp [over,middle,bitAt,a,← Nat.not_lt, Nat.mod_eq_of_lt]

def ultra (v : Point) : M :=
  let s := v.s
  let d := s.data v.a 0
  let m := saved (branch 128 (table s.i.old)
    (fun x => if s.i.rho && x.testBit 0 then table s.i.old 4 x else x)
    (if s.i.eps then 4 else 0))
  let r (a : Addr s.i) := fun x => evalArg x (read m (sigOf a))
  let m₁ := saved (branch 256 m (r s.x) (num d.r))
  let m₂ := saved (branch 512 m₁ (middle 256 m (r s.y) (num d.d)) (num d.s))
  saved (branch 1024 m₂ (middle 512 m₁ (middle 256 m (r s.z) (num d.e)) (num d.f)) (num d.t))

theorem ultra_eq (v : Point) : ultra v = prod v := by
  simp only [ultra,branch_eq,middle_eq,saved_eq,evalArg_eq]
  rfl
end Fast
end Gruppen2048.Flat.V
