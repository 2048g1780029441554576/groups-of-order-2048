module
public import Gruppen2048.FlatSFlags

/-! Zeugen für die einzelnen Erzeugerwechsel. 0 bis 7 ändern w,
8 bis 39 ändern z im alten Kern, 40 bis 43 wechseln den Kern. -/
@[expose] public section
namespace Gruppen2048.Flat.S

abbrev Move := Fin 44
variable {i : I}

def witness (i : I) := (if i.val < 2 then (if i.val = 0 then 0x84000180300001800001800000010400000030000000000000000001421831c0200001c01421c0200001421011c0200001c01c01c0200001421831c0200001c01421c0200001421011c0200001c01c01c0200001421831c0200001c01421c0200001421011c0200001c01c01c0200001421831c0200001c01421c0200001421011c0200001c01c01c02000008204100000000000000000000000820c300000000000082000000000820c30000000000008200000000082041000000000000000000000008204100000000000000000000000820c300000000000082000000000820c3000000000000820000000008204100000000000000000000000c09e00c0080001c08e01c000000180180180080000800800800800004096004000000140860140080001001001000000000000000000 else 0x10860c0100700001000001000000018600000030000000000000000071420001c0020001c01c01c00a0051420801c0020021c01401c00a0051420801c0020021c01401c00a0071420001c0020001c01c01c00a0071420001c0020001c01c01c00a0051420801c0020021c01401c00a0051420801c0020021c01401c00a0071420001c0020001c01c01c00a00708214000008002000080000000050821c0000080000000000000000708214000008002000080000000050821c0000080000000000000000708214000008002000080000000050821c0000080000000000000000708214000008002000080000000050821c000008000000000000000200c09c00c000020140840140000001001001000000008008008008020040940040080201c08c01c0080001801801800800000000000000) else (if i.val = 2 then 0x84000180300001800001800000010400000030000000000000000001421011c0200001c01c01c0200001421831c0200001c01421c0200001421011c0200001c01c01c0200001421831c0200001c01421c0200001421011c0200001c01c01c0200001421831c0200001c01421c0200001421011c0200001c01c01c0200001421831c0200001c01421c02000008204100000000000000000000000820c300000000000082000000000820c30000000000008200000000082041000000000000000000000008204100000000000000000000000820c300000000000082000000000820c3000000000000820000000008204100000000000000000000000c09620c0080001c08621c00000018018018008000080080080080000409e2040000001408e2140080001001001000000000000000000 else 0x10860c0100700001000001000000018600000030000000000000000051420801c0020021c01401c00a0071420001c0020001c01c01c00a0071420001c0020001c01c01c00a0051420801c0020021c01401c00a0051420801c0020021c01401c00a0071420001c0020001c01c01c00a0071420001c0020001c01c01c00a0051420801c0020021c01401c00a00708214000008002000080000000050821c0000080000000000000000708214000008002000080000000050821c0000080000000000000000708214000008002000080000000050821c0000080000000000000000708214000008002000080000000050821c000008000000000000000220c09400c0000221408c01400000010010010000000080080080080220409c0040080221c08401c0080001801801800800000000000000))
def sh (i : I) (m : Move) (a : U) := (witness i).testBit (56*m.val+a.val)
def adj (i : I) (m : Move) (a : U) : K i := elt (witness i >>> (56*m.val+8+6*a.val))
def W (i : I) (m : Move) : K i := elt (if m.val < 8 then 1+2*m.val else 1)
def Z (i : I) (m : Move) : K i :=
  elt (if 8 ≤ m.val ∧ m.val < 40 then 16+(m.val-8)%16+32*((m.val-8)/16) else 16)
def Y (m : Move) : U :=
  ⟨(m.val-40)%2 + 4*((m.val-40)/2),by omega⟩
def dest (i : I) (m : Move) : I :=
  if i.val.testBit 0 && B (Y m) then ⟨(i.val+2)%4,by omega⟩ else i

def R (i : I) (m : Move) := br (W i m) (Z i m) (Y m)
def A (i : I) (m : Move) (e : Bool) :=
  Z i m * act (Y m) (Z i m) * alter (corr i (Y m) (Y m)) e

def readK (i : I) (m : Move) (e : Bool) (x : K (dest i m)) : K i :=
  W i m ^ (x.x.val%4) * R i m ^ (x.x.val/4%4) * A i m e ^ (x.x.val/32)

def localCheck (i : I) (m : Move) (a : U) (e f g : Bool) (h : K i) : Prop :=
  let L := readK i m e
  oddZ h = false ∧
  h * act a (W i m) = L (act a w) * h ∧
  h * act a (Z i m) * alter (corr i a (Y m)) f =
    L (act a z * z⁻¹) * (Z i m * act (Y m) h * alter (corr i (Y m) a) g) ∧
  h * act a h * corr i a a = alter (L (corr (dest i m) a a)) (sh i m a)

instance (i m a e f g h) : Decidable (localCheck i m a e f g h) := by
  unfold localCheck
  dsimp only
  infer_instance

def enabled (i : I) (m : Move) (a : U) : Bool :=
  (ok i false (Y m) && ok i false a) || (ok i true (Y m) && ok i true a)

def Check (i : I) (m : Move) : Prop :=
  ∀ a, enabled i m a = true → ∀ e f g : Bool,
  localCheck i m a e f g (adj i m a) ∨ localCheck i m a e f g (u * adj i m a)

instance (i m) : Decidable (Check i m) := by unfold Check; infer_instance

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem words : ∀ i, ∀ k : K i, oddZ k = false →
    k = (w : K i)^(k.x.val%4)*r^(k.x.val/4%4)*(z^2)^(k.x.val/32) := by decide +kernel
theorem words_ok : ∀ i a, oddZ (act a (w : K i)) = false ∧
    oddZ (act a (z : K i)*z⁻¹) = false ∧ oddZ (corr i a a) = false := by decide +kernel

theorem pair_ok : ∀ i m, primeW (W i m) ∧ oddZ (Z i m) = true ∧ C (Y m) = false ∧
    (R i m)^2 = v ∧
    (∀ e, (A i m e)^2 = (if (dest i m).val.testBit 1 then v else 1)) ∧
    br (R i m) (Z i m) (Y m) =
      (if (dest i m).val.testBit 0 then (W i m)^2 else (W i m)^2*v) ∧ sh i m 0 = false := by
  decide +kernel

theorem injI : ∀ i j : I, i.val.testBit 0 = j.val.testBit 0 →
    i.val.testBit 1 = j.val.testBit 1 → i = j := by decide +kernel

end Gruppen2048.Flat.S
