module
public import Gruppen2048.FlatVSum
public import Gruppen2048.FlatVForms

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

abbrev ActiveIndices := {i : Index // Active i}

def coreEquiv : Fin 32 ≃ ActiveIndices :=
  ⟨fun k => ⟨indexAt k.val,index_active k⟩,fun i => rowOf i.val,index_row,
    fun i => Subtype.ext (row_index i.val i.property)⟩

abbrev Unfolded := Σ i : ActiveIndices, Choices i.val

def coreChange : Catalogue ≃ Unfolded :=
  Equiv.sigmaCongr coreEquiv (fun _ => Equiv.refl _)

def ExactAtlas := ∀ s : Site, s.Confirm (Tab.value (atlas s.i) s.n.val)

namespace ExactAtlas

def unpack (h : ExactAtlas) (u : Unfolded) : Point :=
  let s : Site := ⟨u.1.val,u.1.property,u.2.1⟩
  ⟨s,u.2.2.val,((h s).2 _).mpr u.2.2.property,(h s).1⟩

def pack (h : ExactAtlas) (v : Point) : Unfolded :=
  ⟨⟨v.s.i,v.s.hi⟩,v.s.n,⟨v.a,((h v.s).2 _).mp v.ok⟩⟩

def change (h : ExactAtlas) : Unfolded ≃ Point where
  toFun := h.unpack
  invFun := h.pack
  left_inv _ := rfl
  right_inv _ := rfl

def enumeration (h : ExactAtlas) : Catalogue ≃ Point := coreChange.trans h.change

theorem card (h : ExactAtlas) : Nat.card Point = Nat.card Catalogue := (Nat.card_congr h.enumeration).symm

end ExactAtlas
end Gruppen2048.Flat.V
