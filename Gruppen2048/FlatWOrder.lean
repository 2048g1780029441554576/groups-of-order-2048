module
public import Gruppen2048.FlatWSignature

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
structure Tags where
  x : ℕ
  y : ℕ
  z : ℕ
  xy : ℕ
  xz : ℕ
  yz : ℕ
  xyz : ℕ

namespace Tags

def clean (x y p : ℕ) := (x = 0 ∧ y = p) ∨ (0 < x ∧ y < p)
instance (x y p : ℕ) : Decidable (clean x y p) := by unfold clean;infer_instance

def good (t : Tags) :=
  (t.x = 0 ∨ t.x < t.y) ∧ (t.y = 0 ∨ t.y < t.z) ∧ 0 < t.z ∧
  clean t.x t.y t.xy ∧ t.xy ≠ t.z ∧ clean t.x t.z t.xz ∧
  clean t.y t.z t.yz ∧ clean t.y t.z t.xyz

instance (t : Tags) : Decidable t.good := by unfold good;infer_instance

def id (t : Tags) := t.x*4096 + t.y*64 + t.z

def atVec (t : Tags) (a : Bits) : ℕ :=
  if a.z then
    if a.y then (if a.x then t.xyz else t.yz) else (if a.x then t.xz else t.z)
  else
    if a.y then (if a.x then t.xy else t.y) else (if a.x then t.x else 0)

def same (t : Tags) (a b : Bits) :=
  (t.x = 0 ∨ a.x = b.x) ∧ (t.y = 0 ∨ a.y = b.y) ∧ a.z = b.z

theorem limits {t : Tags} (h : t.good) (a : Bits) (ha : a ≠ Bits.O) :
    t.x ≤ t.atVec a ∧ (a ≠ Bits.X → t.y ≤ t.atVec a) ∧ (a.z = true → t.z ≤ t.atVec a) ∧
    (t.atVec a = t.x → t.same a Bits.X) ∧ (t.atVec a = t.y → t.same a Bits.Y) ∧
    (t.atVec a = t.z → t.same a Bits.Z) := by
  unfold good clean at h
  obtain ⟨l,m,n⟩ := a
  cases l <;> cases m <;> cases n <;>
    simp [atVec,same,Bits.O,Bits.X,Bits.Y,Bits.Z] at ha ⊢ <;> omega
end Tags

variable {i : Index}

def tags (i : Index) (n : ℕ) :=
  let x := address i ((grids i).X n)
  let y := address i ((grids i).Y n)
  let z := address i ((grids i).Z n)
  let xy := composeAt x y
  Tags.mk x.val y.val z.val xy.val (composeAt x z).val (composeAt y z).val (composeAt xy z).val

def distinct (i : Index) := ∀ n : Fin (grids i).size,
  (tags i n.val).good ∧ (n.val+1 < (grids i).size → (tags i n.val).id < (tags i (n.val+1)).id)
instance (i : Index) : Decidable (distinct i) := by unfold distinct;infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem distinct0 : distinct ⟨0,false,false⟩ := by decide +kernel

end Steps
end Gruppen2048.Flat.V
