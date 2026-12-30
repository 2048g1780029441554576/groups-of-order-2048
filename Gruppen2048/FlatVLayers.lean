module
public import Gruppen2048.FlatVExtract
public import Gruppen2048.FlatLLevel
public import Gruppen2048.FlatLInstances

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle

namespace Index
variable {i : Index}

def odd (a : i.N) := oddZ a.low
def mark (a : i.N) := a.low.x.val.testBit 0

theorem tau_odd : ∀ l c, ∀ x : K l, oddZ (tau c x) = oddZ x := by decide +kernel
theorem tau_mark : ∀ l c, ∀ x : K l, (tau c x).x.val.testBit 0 = x.x.val.testBit 0 :=
  by decide +kernel
theorem mark_right : ∀ l, ∀ x : K l, ∀ k,
    (x*gen k).x.val.testBit 0 = (x.x.val.testBit 0 ^^ (gen k : K l).x.val.testBit 0) :=
  by decide +kernel

theorem mark1 : ∀ l, (1 : K l).x.val.testBit 0 = false := by decide +kernel
theorem markv : ∀ l, (v : K l).x.val.testBit 0 = false := by decide +kernel

theorem old_mark {l} (a b : K l) :
    (a*b).x.val.testBit 0 = (a.x.val.testBit 0 ^^ b.x.val.testBit 0) := by
  induction b using ind with
  | h => rw [mul_one,mark1,Bool.xor_false]
  | step y ih j => rw [← mul_assoc,mark_right,mark_right,ih,Bool.xor_assoc]

theorem odd_mulN (a b : i.N) : odd (a*b) = (odd a ^^ odd b) := by
  change oddZ (a.low*i.step.turn a.flag b.low*i.step.carry a.flag b.flag) = _
  rw [odd_mul,odd_mul]
  have h : oddZ (i.step.turn a.flag b.low) = oddZ b.low := by
    unfold Step.turn;split;exact tau_odd _ _ _;rfl
  have k : oddZ (i.step.carry a.flag b.flag) = false := by
    unfold Step.carry;split
    · change oddZ (if i.eps then (v : K i.old) else 1) = _
      split;exact ov _;exact o1 _
    exact o1 _
  rw [h,k,Bool.xor_false];rfl

theorem mark_mul (a b : i.N) : mark (a*b) = (mark a ^^ mark b) := by
  change (a.low*i.step.turn a.flag b.low*i.step.carry a.flag b.flag).x.val.testBit 0 = _
  rw [old_mark,old_mark]
  have h : (i.step.turn a.flag b.low).x.val.testBit 0 = b.low.x.val.testBit 0 := by
    unfold Step.turn;split;exact tau_mark _ _ _;rfl
  have k : (i.step.carry a.flag b.flag).x.val.testBit 0 = false := by
    unfold Step.carry;split
    · change (if i.eps then (v : K i.old) else 1).x.val.testBit 0 = _
      split;exact markv _;exact mark1 _
    exact mark1 _
  rw [h,k,Bool.xor_false];rfl

theorem flag_mul (a b : i.N) : (a*b).flag = (a.flag ^^ b.flag) := rfl

def phi (i : Index) : Subgroup i.N where
  carrier := {a | odd a = false}
  one_mem' := o1 i.old
  mul_mem' {a b} ha hb := by
    change odd (a*b) = false
    rw [odd_mulN,show odd a = false from ha,show odd b = false from hb];rfl
  inv_mem' {a} ha := by
    have h := odd_mulN a a⁻¹
    rw [mul_inv_cancel,show odd a = false from ha,Bool.false_xor] at h
    exact h.symm.trans (o1 i.old)

def floor (i : Index) (n : ℕ) := (L.H i.old n).map i.step.inc

theorem phi_mem {a : i.N} : a ∈ i.phi ↔ 1 ≤ dep a.low := odd_dep i.old a.low

theorem floor_mem {a : K i.old} {n : ℕ} (hn : n ≤ 6) :
    i.step.inc a ∈ i.floor n ↔ n ≤ dep a :=
  ⟨by rintro ⟨b,hb,e⟩;rw [← i.step.inj e];exact (memH hn).mp hb,
    fun h => ⟨a,(memH hn).mpr h,rfl⟩⟩

theorem cardH (l : I) (n : ℕ) (hn : 1 ≤ n) (hl : n ≤ 6) :
    Nat.card (L.H l n) = qty n := by
  have hi := pack_ok l ⟨n,by omega⟩ hn
  have hu := unpack_ok l ⟨n,by omega⟩ hn
  let e : Fin (qty n) ≃ L.H l n :=
    ⟨fun m => ⟨pack l n m,(memH hl).mpr (hi m).1⟩,fun x => unpack n x.val,
     fun m => (hi m).2,fun x => Subtype.ext (hu x.val ((memH hl).mp x.property))⟩
  rw [← Nat.card_congr e,Nat.card_fin]

theorem card_phi (i : Index) : Nat.card i.phi = 128 := by
  let e : i.phi ≃ (L.H i.old 1 × Bool) :=
    ⟨fun a => (⟨a.val.low,phi_mem.mp a.property⟩,a.val.flag),
     fun a => ⟨⟨a.1.val,a.2⟩,phi_mem.mpr a.1.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,cardH _ _ (by decide) (by decide)]
  rw [Nat.card_eq_fintype_card,Fintype.card_bool];rfl

theorem card_image {N G : Type} [Group N] [Group G] (j : N →* G)
    (hj : Function.Injective j) (D : Subgroup N) : Nat.card (D.map j) = Nat.card D := by
  let g : D → D.map j := fun a => ⟨j a,⟨a,a.property,rfl⟩⟩
  have h : Function.Bijective g := by
    refine ⟨fun a b e => Subtype.ext (hj (congrArg Subtype.val e)),?_⟩
    rintro ⟨x,a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective g h)).symm

end Index
end Gruppen2048.Flat.V
