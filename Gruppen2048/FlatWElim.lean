module
public import Gruppen2048.FlatWMatrix

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open Bits

namespace Matrix
def unit : Matrix := ⟨X,Y,Z⟩
def xy (m : Matrix) : Matrix := ⟨m.x,add m.x m.y,m.z⟩
def yx (m : Matrix) : Matrix := ⟨add m.y m.x,m.y,m.z⟩
def xz (m : Matrix) : Matrix := ⟨m.x,m.y,add m.x m.z⟩
def yz (m : Matrix) : Matrix := ⟨m.x,m.y,add m.y m.z⟩

def cost (m : Matrix) :=
  let d := if m.x = X ∧ m.y = Y then 0 else
           if m.x = X ∨ m.y = Y then 1 else
           if m.x = Y ∧ m.y = X then 3 else 2
  3*d + m.z.x.toNat + m.z.y.toNat

def fits (m : Matrix) (a b : Bool) :=
  (a = true ∨ (m.x.x = true ∧ m.y.x = false ∧ m.z.x = false)) ∧
  (b = true ∨ (m.x.y = false ∧ m.y.y = true ∧ m.z.y = false)) ∧
  m.x.z = false ∧ m.y.z = false ∧ m.z.z = true
def advances (m : Matrix) (a b : Bool) :=
  m = unit ∨
  (a = true ∧ m.xy.cost < m.cost) ∨ (b = true ∧ m.yx.cost < m.cost) ∨
  (a = true ∧ m.xz.cost < m.cost) ∨ (b = true ∧ m.yz.cost < m.cost)

instance (m : Matrix) (a b : Bool) : Decidable (m.fits a b) := by unfold fits;infer_instance
instance (m : Matrix) (a b : Bool) : Decidable (m.advances a b) := by unfold advances;infer_instance

def elem (k : Fin 8) : Bits := ⟨k.val.testBit 0,k.val.testBit 1,k.val.testBit 2⟩
def number (v : Bits) : Fin 8 := ⟨(v.x.toNat+2*v.y.toNat+4*v.z.toNat)%8,by omega⟩
theorem elem_number (v : Bits) : elem (number v) = v := by
  obtain ⟨x,y,z⟩ := v;cases x <;> cases y <;> cases z <;> rfl

set_option maxHeartbeats 60000000 in
theorem check_elim : ∀ x y z : Fin 8, ∀ a b : Bool, let m := Matrix.mk (elem x) (elem y) (elem z)
    m.regular → m.fits a b → m.advances a b := by decide +kernel

theorem elim {m : Matrix} {a b : Bool} (hr : m.regular) (hf : m.fits a b) :
    m.advances a b := by
  have hh := check_elim (number m.x) (number m.y) (number m.z) a b
  simp only [elem_number] at hh
  exact hh hr hf

theorem fits_of_tags {m : Matrix} {t : Tags} (hg : t.good)
    (h : t.atVec m.x = t.x ∧ t.atVec m.y = t.y ∧ t.atVec m.z = t.z) (hr : m.regular) :
    m.fits (decide (t.x = 0)) (decide (t.y = 0)) := by
  have a := (Tags.limits hg m.x hr.1).2.2.2.1 h.1
  have b := (Tags.limits hg m.y hr.2.1).2.2.2.2.1 h.2.1
  have c := (Tags.limits hg m.z hr.2.2.1).2.2.2.2.2 h.2.2
  simp only [Tags.same,X,Y,Z] at a b c
  simp only [fits,decide_eq_true_eq]
  tauto

end Matrix
#print axioms Matrix.elim
end Steps
end Gruppen2048.Flat.V
