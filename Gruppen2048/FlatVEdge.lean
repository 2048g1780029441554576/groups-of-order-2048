module
public import Gruppen2048.FlatVInspect

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

structure ProofRow where
  B : ℕ
  Z : ℕ
  H : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

namespace ProofRow
variable {u v : Param} (e : ProofRow)

def images (v : Param) : Images (raw v).M :=
  ⟨decoded (raw v) e.B,decoded (raw v) e.Z,decoded (raw v) e.H⟩

def check (u v : Param) :=
  inspect (raw u) (raw v) (e.images v) (decoded (raw v) e.x) (decoded (raw v) e.y) (decoded (raw v) e.z)

instance (u v : Param) : Decidable (e.check u v) := by unfold check;infer_instance

def bits (n : ℕ) : Bits := ⟨n.testBit 8,n.testBit 9,n.testBit 10⟩
def cols : Columns := ⟨bits e.Z,bits e.x,bits e.y,bits e.z⟩

theorem sound (h : e.check u v) : Arrow (raw u) (raw v) e.cols := by
  refine ⟨_,_,_,_,(inspect_iff (raw_good v) _ _ _ _).mp h,?_⟩
  simp only [columnsOf,vec_proj]
  rfl

theorem use (h : e.check u v) : Across u v e.cols := (e.sound h).band

end ProofRow

theorem certified (u v : Param) : label u = label v ↔ ∃ e : ProofRow, e.check u v := by
  constructor
  · intro h
    obtain ⟨g,x,y,z,hl⟩ := (link_iff u v).mp h
    have hh : Arrow (raw u) (raw v) (columnsOf (triple v) g x y z) := by
      rw [raw_eq,raw_eq]
      exact ⟨g,x,y,z,hl,rfl⟩
    obtain ⟨⟨B,Z,H⟩,x,y,z,he,_⟩ := hh
    obtain ⟨b,hb⟩ := decode_all B
    obtain ⟨a,ha⟩ := decode_all Z
    obtain ⟨c,hc⟩ := decode_all H
    obtain ⟨d,hd⟩ := decode_all x
    obtain ⟨f,hf⟩ := decode_all y
    obtain ⟨k,hk⟩ := decode_all z
    refine ⟨⟨b,a,c,d,f,k⟩,?_⟩
    simp only [ProofRow.check,ProofRow.images,hb,ha,hc,hd,hf,hk]
    exact (inspect_iff (raw_good v) _ _ _ _).mpr he
  rintro ⟨e,he⟩
  have hh := e.sound he
  rw [raw_eq,raw_eq] at hh
  obtain ⟨g,x,y,z,h,_⟩ := hh
  exact (link_iff _ _).mpr ⟨g,x,y,z,h⟩

#print axioms certified
#print axioms ProofRow.use
end Gruppen2048.Flat.V
