module
public import Gruppen2048.FlatVMatrix

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {u v : Param}

def Across (u v : Param) (m : Columns) :=
  ∀ a : Six Bool, label (u.1,change6 u.2 (m.pull u.1.s a)) = label (v.1,change6 v.2 a)

theorem whole_fibre (e : GroupOf u ≃* GroupOf v) : Across u v (Columns.read e) := by
  intro a
  have he := transfer e (Bits.bil (triple v) a)
  have hc : ((Bits.bil (triple v) a).pull e).delta = (Columns.read e).pull u.1.s a :=
    Columns.pull_eq u.1 u.2 e a
  unfold shiftBy at he
  rw [hc,Bits.pure_delta] at he
  exact he

def columnsOf {i : Index} (p : Triple i.N) (g : Images p.M) (x y z : p.M) : Columns :=
  ⟨Bits.proj p g.Z,Bits.proj p x,Bits.proj p y,Bits.proj p z⟩

theorem Link.band {g : Images (GroupOf v)} {x y z : GroupOf v}
    (l : Link (triple u) g x y z) : Across u v (columnsOf (triple v) g x y z) := by
  have he : Nat.card (GroupOf u) = Nat.card (GroupOf v) := by
    rw [GroupOf,GroupOf,Triple.card,Triple.card,Index.size,Index.size]
  let e : GroupOf u ≃* GroupOf v := MulEquiv.ofBijective l.fit.hom
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨l.inj (good u),he⟩)
  have hc : Columns.read e = columnsOf (triple v) g x y z := by
    have hz : l.laws.hom u.1.s.i.Z = g.Z := congrArg Images.Z l.laws.hom_view
    have eq (a : GroupOf u) : e a = l.fit.hom a := rfl
    simp only [Columns.read,eq,l.fit.base,hz,l.fit.xval,l.fit.yval,l.fit.zval,columnsOf]
  rw [← hc]
  exact whole_fibre e

theorem plus_zero (a : Form) : change6 a (unpack6 0) = a := by
  have hh : plus6 (unpack6 a) (unpack6 0) = unpack6 a := by
    change plus6 _ ⟨false,false,false,false,false,false⟩ = _
    simp [plus6]
  rw [change6,hh,six_right]

theorem zero_plus (a : Form) : change6 0 (unpack6 a) = a := by
  have hh : plus6 (unpack6 0) (unpack6 a) = unpack6 a := by
    change plus6 ⟨false,false,false,false,false,false⟩ _ = _
    simp [plus6]
  rw [change6,hh,six_right]

theorem Across.all {m : Columns} {p : Point} (h : Across u (p,0) m) (b : Form) :
    label (u.1,change6 u.2 (m.pull u.1.s (unpack6 b))) = label (p,b) := by
  have he := h (unpack6 b)
  rw [show (p,(0 : Form)).2 = 0 from rfl,zero_plus] at he
  exact he

#print axioms Link.band
#print axioms Across.all
end Gruppen2048.Flat.V
