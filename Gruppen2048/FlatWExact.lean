module
public import Gruppen2048.FlatWInterval0
public import Gruppen2048.FlatWInterval1
public import Gruppen2048.FlatWInterval2
public import Gruppen2048.FlatWInterval3
public import Gruppen2048.FlatWInterval4
public import Gruppen2048.FlatWInterval5
public import Gruppen2048.FlatWInterval6
public import Gruppen2048.FlatWInterval7
@[expose] public section
namespace Gruppen2048.Flat.V.Forest
open Binary Chain PC
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
namespace Simd
theorem allRows : Block swatches 0 count :=
  (Block.join (Block.join (Block.join blockFlatWInterval0 blockFlatWInterval1) (Block.join blockFlatWInterval2 blockFlatWInterval3)) (Block.join (Block.join blockFlatWInterval4 blockFlatWInterval5) (Block.join blockFlatWInterval6 blockFlatWInterval7)))
end Simd

theorem exact_431111 : profileCount [4,3,1,1,1,1] = 52719 :=
  Simd.allRows.complete

theorem exact_target : Nat.card Target = 36047 :=
  (reduce_431111 Chain.fall43).mp exact_431111

theorem separation : Function.Injective (label ∘ data.param) :=
  count_iff.mp exact_431111

#print axioms exact_431111
#print axioms exact_target
#print axioms separation
end Gruppen2048.Flat.V.Forest
