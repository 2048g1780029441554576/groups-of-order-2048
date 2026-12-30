module
public import Gruppen2048.FlatWBase

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
variable (v : Point)
abbrev p := raw (v,0)
def first := up 256 (base v.s.i) (row v.s.x) (num (p v).r.q)
def mid := up 512 (first v) (over 256 (base v.s.i) (row v.s.y) (num (p v).d)) (num (p v).s.q)
def fPack : Pack (p v).r.M 512 (first v) :=
  (nPack _).lift _ _ _ (row_pack v.s.x) rfl

def mPack : Pack (p v).second.M 1024 (mid v) :=
  (fPack v).lift _ _ _ ((nPack _).over_code (p v).rs (row_pack v.s.y)) rfl

def model : Pack (p v).M 2048 (prod v) :=
  (mPack v).lift _ _ _
    ((fPack v).over_code (Step.parallel (p v).rs (p v).rt (p v).st (p v).diamond)
      ((nPack _).over_code (p v).rt (row_pack v.s.z))) rfl

theorem code_model (a : (p v).M) : (model v).code a =
    join 1024 (join 512 (join 256 (num a.low.low.low) a.low.low.flag) a.low.flag) a.flag := rfl

set_option maxRecDepth 8192
theorem code_decode (x : ℕ) (h : x < 2048) : (model v).code (decoded (p v) x) = x := by
  have hh : ∀ a : Fin 2048, join 1024 (join 512 (join 256
      (a.val%128 + if decide (128 ≤ a.val%256) then 128 else 0) (a.val.testBit 8)) (a.val.testBit 9))
      (a.val.testBit 10) = a.val := by decide +kernel
  rw [code_model]
  change join 1024 (join 512 (join 256 ((x%256)%128 + if decide (128 ≤ x%256) then 128 else 0)
    (x.testBit 8)) (x.testBit 9)) (x.testBit 10) = x
  rw [show (x%256)%128 = x%128 from by omega]
  exact hh ⟨x,h⟩
end Fast
#print axioms Fast.code_decode
end Gruppen2048.Flat.V
