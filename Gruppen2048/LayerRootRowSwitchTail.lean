module

public import Gruppen2048.LayerRootRowSwitchPrefix
public import Gruppen2048.LayerRootRowSwitchPlanes

/-! The projected parameters are the actual last bits of the full affine point. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Third.Wide Switch Eval

variable {m n k : ℕ} {a : Work}

def lastBits (k m : ℕ) (y : Vec n) : Vec m :=
  fun i => if hi : k + i.val < n then y ⟨k+i.val,hi⟩ else 0

theorem last_point (b : Switch.Block) (hn : k+m = b.cols.length) (hz : b.start >>> k = 0)
    (x : Vec b.free.length) :
    lastBits k m (b.point x) = matrix m b.free.length (b.free.map (· >>> k)) x := by
  funext i
  have hi : k+i.val < b.cols.length := by omega
  have hi' : unpack b.cols.length b.start ⟨k+i.val,hi⟩ = 0 := by
    have hh := congrFun (congrArg (unpack m) hz) i
    rw [unpack_zero] at hh
    simpa only [unpack,Nat.testBit_shiftRight,Pi.zero_apply] using hh
  simp only [lastBits,hi,dite_true,Switch.Block.point,Pi.add_apply,hi',zero_add]
  simp only [Switch.Block.B,
    matrix,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,col,
    entry (· >>> k) (show (0 : ℕ) >>> k = 0 by simp),unpack,Nat.testBit_shiftRight]

theorem last_solution (b : Switch.Block) (qs : List Formula) (s : System)
    (hb : b.test = true) (hn : b.free.length = n)
    (hm : k+m = b.cols.length) (hz : b.start >>> k = 0)
    (x : {x : Vec n // solve qs s x}) :
    lastBits k m (lowerEquiv b qs s hb hn x).val =
      matrix m n (b.free.map (· >>> k)) x.val := by
  subst n
  exact last_point b hm hz x.val

theorem last_free (ha : a.ok = true)
    (hm : k+m = a.lower.cols.length) (hz : a.lower.start >>> k = 0) (x : a.Free) :
    lastBits k m (Work.freeEquiv ha x).2.val =
      matrix m a.system.cols.length (a.lower.free.map (· >>> k)) x.2.val :=
  last_solution _ _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
    (eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).2) hm hz x.2

def single (a : Work) (p : ℕ) :=
  let m := a.lower.cols.length - 50
  (50 + m == a.lower.cols.length) && (a.lower.start >>> 50 == 0) &&
    leading m p (a.lower.free.map (· >>> 50))

theorem nonzero (ha : a.ok = true) {p : ℕ} (hp : a.system.extra = some p)
    (h : single a p = true) (y : a.Domain) :
    lastBits 50 (a.lower.cols.length-50) y.2.val ≠ 0 := by
  obtain ⟨x,rfl⟩ := (Work.freeEquiv ha).surjective y
  simp only [single,Bool.and_eq_true,beq_iff_eq] at h
  have hn : (a.lower.free.map (· >>> 50)).length = a.system.cols.length :=
    (List.length_map (· >>> 50)).trans (eq_of_beq (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ha).1).2)
  rw [last_free ha h.1.1 h.1.2,Ne,prefix_iff hn h.2]
  have hz := x.2.property.2
  rw [hp] at hz
  exact hz

#print axioms last_point
#print axioms last_free
#print axioms nonzero

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
