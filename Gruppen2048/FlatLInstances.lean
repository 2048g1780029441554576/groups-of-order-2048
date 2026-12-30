module
public import Gruppen2048.FlatLBundle
public import Gruppen2048.FlatLBracket
public import Gruppen2048.FlatLTests

@[expose] public section
namespace Gruppen2048.Flat.L
open scoped commutatorElement

instance : LayerFacts where
  dep_inv := dep_inv
  dep_sq := dep_sq
  dep_act := dep_act
  odd_right := odd_right
  odd_act := odd_act
  odd_dep := odd_dep
  dep_last := dep_last
  dep_mul := dep_mul
  dep_gen := dep_gen
  deep₁ := deep₁
  deep₂ := deep₂
  deep₃ := deep₃
  deep₄ := deep₄
  deep₅ := deep₅
  pack_ok := pack_ok
  unpack_ok := unpack_ok

instance : MoveFacts := ⟨checked⟩

end Gruppen2048.Flat.L
