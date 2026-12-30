module
public import Gruppen2048.FlatVBits

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Tab
variable {i : Index}

def fixed (x : Addr i) (q : i.N) (j : Fin 6) := both j fun h =>
  hold ((actionImg i x).read (lift1 q h) = lift1 q h)

def edges (x y : Addr i) (a b d : i.N) (j k l : Fin 6) :=
  let α := (actionImg i x).read (i:=i)
  let β := (actionImg i y).read (i:=i)
  (both l fun p => both j fun q =>
    hold (lift1 d p * α (lift1 d p) * lift1 a q = β (lift1 a q))) &&&
  (both l fun p => both k fun q =>
    hold (β (lift1 d p) * lift1 d p * α (lift1 b q) = lift1 b q))

def tri (s : Site) :=
  let u := s.base
  let α := (actionImg s.i s.x).read (i:=s.i)
  let β := (actionImg s.i s.y).read (i:=s.i)
  let γ := (actionImg s.i s.z).read (i:=s.i)
  both 1 fun p => both 3 fun q => both 4 fun r =>
    hold (lift1 u.f r * β (lift1 u.e q) * lift1 u.d p =
      γ (lift1 u.d p) * lift1 u.e q * α (lift1 u.f r))

def all (s : Site) :=
  let u := s.base
  fixed s.x u.r 0 &&& fixed s.y u.s 2 &&& fixed s.z u.t 5 &&&
  edges s.x s.y u.r u.s u.d 0 2 1 &&& edges s.x s.z u.r u.t u.e 0 5 3 &&&
  edges s.y s.z u.s u.t u.f 2 5 4 &&& tri s &&& span s

theorem all_spec (s : Site) (a : Form) :
    (all s).testBit a.val = true ↔ s.eligible (s.data a 0) := by
  simp only [all,Nat.testBit_and,Bool.and_eq_true,span_spec,fixed,edges,tri,
    both_spec,hold_spec,lift_spec,Site.eligible,Site.data,Six.varyAll,Meets,and_assoc]
  rfl

def compute (s : Site) :=
  if s.i.rho then (if s.eligible (s.data 0 0) then 1 else 0) else all s

theorem compute_spec (s : Site) (a : Form) :
    (compute s).testBit a.val = true ↔ s.accepts a := by
  unfold compute
  cases h : s.i.rho
  · simp [all_spec,Site.accepts,FreeH,h]
  by_cases ha : a = 0
  · subst a
    by_cases hu : s.eligible (s.data 0 0) <;> simp [hu,Site.accepts,FreeH,h]
  have hv : a.val ≠ 0 := fun h => ha (Fin.ext h)
  have he : (1 : ℕ).testBit a.val = false := by
    simpa using Nat.testBit_two_pow_of_ne (n:=0) (m:=a.val) (Ne.symm hv)
  by_cases hu : s.eligible (s.data 0 0) <;> simp [hu,Site.accepts,FreeH,h,ha,he]

def Right (s : Site) (m : ℕ) := s.conn ∧ compute s = m
instance (s : Site) (m : ℕ) : Decidable (Right s m) := by unfold Right;infer_instance

theorem right {s : Site} {m : ℕ} (h : Right s m) : s.Confirm m :=
  ⟨h.1,fun a => by rw [← h.2,compute_spec]⟩

end Tab
end Gruppen2048.Flat.V
