module
public import Gruppen2048.FlatVFinish

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

def pointAt (s : Site) (a : Form)
    (h : (Tab.value (atlas s.i) s.n.val).testBit a.val = true) : Point :=
  ⟨s,a,((accepted s).2 _).mpr h,(accepted s).1⟩

def row3 := pointAt site0 3 (by decide +kernel)
def row4 := pointAt site0 4 (by decide +kernel)
def row6 := pointAt site0 6 (by decide +kernel)
def shear' : ProofRow := ⟨1,32,128,768,512,1024⟩

theorem tree_sample :
    (Route.mk pilot2 0 shear').works row3 ∧
    (Route.mk pilot5 0 shear').works row4 ∧
    (Route.mk pilot1 0 shear).works pilot5 ∧
    (Route.mk pilot2 0 shear).works row6 := by decide +kernel

theorem reduce_sample : Reduce row3 pilot2 ∧ Reduce row4 pilot1 ∧ Reduce pilot5 pilot1 ∧
    Reduce row6 pilot2 := by
  obtain ⟨a,b,c,d⟩ := tree_sample
  refine ⟨direct (e:=shear') (a:=0) a,?_,direct (e:=shear) (a:=0) c,direct (e:=shear) (a:=0) d⟩
  intro q
  exact ⟨_,((Route.same _ c _).trans (Route.same _ b q))⟩

#print axioms reduce_sample
end Gruppen2048.Flat.V
