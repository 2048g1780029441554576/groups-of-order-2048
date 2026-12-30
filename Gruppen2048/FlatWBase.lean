module
public import Gruppen2048.FlatWPack

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
variable {i : Index} {k : ℕ} {m : M} {G : Type} [Group G]

def spinePack (l : L.I) : Pack (L.K l) 128 (table l) where
  code x := x.x.val
  unit := rfl
  mul _ _ := rfl
  bound a := a.x.isLt
  inj := by rintro ⟨x⟩ ⟨y⟩ h;exact congrArg L.K.mk (Fin.ext h)

def nPack (i : Index) : Pack i.N 256 (base i) :=
  (spinePack i.old).lift i.step _ _ (by
    intro a
    change (if i.rho && a.x.val.testBit 0 then table i.old 4 a.x.val else a.x.val) =
      (tau i.rho a).x.val
    unfold tau;split <;> rfl) (by
      change (if i.eps then 4 else 0) = (if i.eps then (L.v : L.K i.old) else 1).x.val
      split <;> rfl)

theorem n_code (a : i.N) : (nPack i).code a = num a := rfl

def encode (c : Pack G k m) (g : Images G) : FrameCode :=
  ⟨c.code g.B,c.code g.T,c.code g.Z,c.code g.H⟩

theorem digits_num (a : i.N) :
    num a%8 = (L.digits a.low).1.val ∧ num a/8%4 = (L.digits a.low).2.1.val ∧
    num a%128/32 = (L.digits a.low).2.2.val ∧ (128 ≤ num a ↔ a.flag = true) := by
  have hh : ∀ x : Fin 128, ∀ b : Bool, let n := x.val + if b then 128 else 0
    n%8 = x.val%8 ∧ n/8%4 = x.val/8%4 ∧ n%128/32 = x.val/32 ∧ (128 ≤ n ↔ b = true) :=
    by decide +kernel
  exact hh a.low.x a.flag

theorem read_code (c : Pack G k m) (g : Images G) (a : i.N) :
    read m (encode c g) (num a) = c.code (g.read a) := by
  obtain ⟨ha,hb,hc,hd⟩ := digits_num a
  simp only [read,encode,ha,hb,hc,hd,c.pow_code,c.times_code,Images.read,readK]
  cases a.flag <;> simp only [Bool.false_eq_true,↓reduceIte,← c.unit,c.times_code]

theorem row_code (x : Addr i) (a : i.N) :
    row x (num a) = num (act x a) := by
  have h := read_code (nPack i) (actionImg i x) a
  rw [n_code,read_act] at h
  exact h

theorem row_pack (x : Addr i) (a : i.N) :
    row x ((nPack i).code a) = (nPack i).code (act x a) := row_code x a

end Fast
end Gruppen2048.Flat.V
