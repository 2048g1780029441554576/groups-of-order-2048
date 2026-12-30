module
public import Gruppen2048.FlatSBracket

@[expose] public section
namespace Gruppen2048.Flat.S

open scoped commutatorElement
open Binary Chain PC LastPair ThirdSingle
variable {i : I} {d n : ℕ}

theorem o1 : ∀ i, oddZ (1 : K i) = false := by decide +kernel
theorem ov : ∀ i, oddZ (v : K i) = false := by decide +kernel
theorem d1 : ∀ i, dep (1 : K i) = 5 := by decide +kernel

theorem odd_mul (x y : K i) : oddZ (x*y) = (oddZ x ^^ oddZ y) := by
  induction y using ind with
  | h => rw [mul_one]; simp [o1]
  | step y ih j => rw [← mul_assoc,odd_right,odd_right,ih,Bool.xor_assoc]

def H (i : I) (n : ℕ) : Subgroup (K i) where
  carrier := {x | min 5 n ≤ dep x}
  one_mem' := by change min 5 n ≤ dep (1 : K i); rw [d1]; exact min_le_left _ _
  mul_mem' := by
    intro x y hx hy
    change min 5 n ≤ dep _ at *
    by_cases h : n = 0
    · omega
    exact le_trans (le_min hx hy) (dep_mul i x y (by omega) (by omega))
  inv_mem' := by
    intro x hx
    change min 5 n ≤ dep x⁻¹
    rw [dep_inv]
    exact hx

theorem memH (hn : n ≤ 5) {x : K i} : x ∈ H i n ↔ n ≤ dep x := by
  change min 5 n ≤ dep x ↔ _
  rw [min_eq_right hn]

theorem H_normal (hn : 1 ≤ n) : (H i n).Normal := by
  have hc (j) (x : K i) (hx : x ∈ H i n) : gen j * x * (gen j)⁻¹ ∈ H i n := by
    change min 5 n ≤ dep x at hx
    have gh : ⁅x,(gen j : K i)⁆ ∈ H i n :=
      le_trans (show min 5 n ≤ min 5 (dep x+1) by omega) (dep_gen i x j (by omega))
    rw [show gen j*x*(gen j)⁻¹ = ⁅x,(gen j : K i)⁆⁻¹ * x by rw [commutatorElement_def]; group]
    exact mul_mem (inv_mem gh) hx
  constructor
  intro x hx g
  revert x
  induction g using ind with
  | h => intro x hx; simpa using hx
  | step g ih j =>
    intro x hx
    simpa only [mul_inv_rev,mul_assoc] using ih _ (hc j x hx)

theorem H_br (hn : 1 ≤ n) (hl : n < 5) {x : K i} (hx : x ∈ H i n) (g : K i) :
    ⁅x,g⁆ ∈ H i (n+1) := by
  have hh := (memH hl.le).mp hx
  induction g using ind with
  | h => simp
  | step g ih j =>
    have hj : ⁅x,(gen j : K i)⁆ ∈ H i (n+1) :=
      (memH hl).mpr (le_trans (by omega : n+1 ≤ min 5 (dep x+1)) (dep_gen i x j (by omega)))
    have hh' := (H_normal (i := i) (by omega : 1 ≤ n+1)).conj_mem _ hj g
    rw [commutatorElement_mul_right_eq_mul_conj]
    simpa only [mul_assoc] using mul_mem ih hh'

namespace Data
variable (a : Data d)
noncomputable abbrev j := a.fac.baseHom
noncomputable def D (n : ℕ) : Subgroup a.M := (H a.i n).map a.j

theorem j_inj : Function.Injective a.j :=
  fun _ _ h => congrArg Factor.Model.a h

theorem memD {x : K a.i} : a.j x ∈ a.D n ↔ x ∈ H a.i n :=
  ⟨by rintro ⟨k,hk,h⟩; rwa [← a.j_inj h],fun h => ⟨x,h,rfl⟩⟩

theorem decode (x : a.M) : a.j x.a * a.fac.lift x.v = x := a.fac.base_mul x.a x.v

theorem card_D (hn : 1 ≤ n) (hl : n ≤ 5) : Nat.card (a.D n) = qty n := by
  have hi := pack_ok a.i ⟨n,by omega⟩ hn
  have hu := unpack_ok a.i ⟨n,by omega⟩ hn
  let e : Fin (qty n) → a.D n := fun m => ⟨a.j (pack a.i n m),
    a.memD.mpr ((memH hl).mpr (hi m).1)⟩
  have hb : Function.Bijective e := by
    constructor
    · intro x y h
      have hh : pack a.i n x = pack a.i n y := a.j_inj (congrArg Subtype.val h)
      exact (hi x).2.symm.trans ((congrArg (unpack n) hh).trans (hi y).2)
    · rintro ⟨g,x,hx,rfl⟩
      exact ⟨unpack n x,Subtype.ext (congrArg a.j (hu x ((memH hl).mp hx)))⟩
  rw [← Nat.card_congr (Equiv.ofBijective e hb),Nat.card_fin]

theorem odd_f (x y : Vec d) : oddZ (a.fac.f x y) = false := by
  change oddZ (corr a.i (a.t x) (a.t y) * bitV a.i (Factor.level a.q x y)) = false
  rw [odd_mul,odd_corr]
  unfold bitV
  split <;> simp [o1,ov]

theorem odd_prod (x y : a.M) : oddZ (x*y).a = (oddZ x.a ^^ oddZ y.a) := by
  change oddZ (x.a*act (a.t x.v) y.a*a.fac.f x.v y.v) = _
  rw [odd_mul,odd_mul,odd_act,a.odd_f,Bool.xor_false]

theorem D_one {x : a.M} : x ∈ a.D 1 ↔ x.v = 0 ∧ oddZ x.a = false := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨rfl,(odd_dep _ _).mpr hk⟩
  · rintro ⟨hv,ho⟩
    exact ⟨x.a,(odd_dep _ _).mp ho,Factor.Model.ext rfl hv.symm⟩

theorem first : series a.M 1 ≤ a.D 1 := by
  have ho (x : a.M) : oddZ (x⁻¹).a = oddZ x.a := by
    have hh := a.odd_prod x x⁻¹
    rw [mul_inv_cancel,show oddZ (1 : a.M).a = false from o1 _] at hh
    revert hh
    generalize oddZ x.a = b
    generalize oddZ (x⁻¹).a = c
    cases b <;> cases c <;> decide
  apply (generated _).mpr
  constructor
  · intro x
    rw [a.D_one,sq,Factor.Model.mul_v,Third.twice,a.odd_prod,Bool.xor_self]
    exact ⟨rfl,rfl⟩
  intro x y
  rw [a.D_one,commutatorElement_def]
  simp only [Factor.Model.mul_v,a.odd_prod,ho]
  constructor
  · change x.val.v + y.v + x.val.v + y.v = 0
    rw [add_assoc,Third.twice]
  · generalize oddZ x.val.a = b
    generalize oddZ y.a = c
    cases b <;> cases c <;> rfl

end Data
end Gruppen2048.Flat.S
