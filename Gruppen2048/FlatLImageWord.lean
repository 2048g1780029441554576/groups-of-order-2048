module
public import Gruppen2048.FlatLEdges

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

open Binary
def word (f : U → Bool) : Fin 256 :=
  ⟨((f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+8*(f 3).toNat+
    16*(f 4).toNat+32*(f 5).toNat+64*(f 6).toNat+128*(f 7).toNat)%256,by omega⟩

theorem bit_word (f : U → Bool) (a : U) : (word f).val.testBit a.val = f a := by
  fin_cases a <;> simp only [Fin.reduceFinMk,word] <;>
    generalize f 0 = v0 <;> generalize f 1 = v1 <;> generalize f 2 = v2 <;>
    generalize f 3 = v3 <;> generalize f 4 = v4 <;> generalize f 5 = v5 <;>
    generalize f 6 = v6 <;> generalize f 7 = v7
  all_goals revert v0 v1 v2 v3 v4 v5 v6 v7; decide +kernel


end Gruppen2048.Flat.L
