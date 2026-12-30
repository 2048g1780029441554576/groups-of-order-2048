module
public import Gruppen2048.FlatVSurvey

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {a : i.N →* i.N} {n m : ℕ}

theorem Index.down (hn : 1 ≤ n) (hl : n ≤ m) (hm : m ≤ 6) : i.floor m ≤ i.floor n := by
  rintro _ ⟨k,hk,rfl⟩
  exact (Index.floor_mem (by omega)).mpr (le_trans hl ((memH hm).mp hk))

theorem Index.normal (hn : 1 ≤ n) (hl : n ≤ 6) : (i.floor n).Normal := by
  constructor
  intro x hx y
  by_cases h : n < 6
  · exact surround hx (floor_le hn h (floor_br hn h x hx y))
  have hh : n = 6 := by omega
  subst n
  obtain ⟨k,hk,rfl⟩ := hx
  rw [dep_last _ _ hk,map_one,mul_one,mul_inv_cancel]
  exact one_mem _

def Same (a : i.N →* i.N) (n : ℕ) (x : i.N) := a x * x⁻¹ ∈ i.floor n

namespace Same
variable {x y : i.N}

theorem one (a : i.N →* i.N) (n : ℕ) : Same a n 1 := by
  rw [Same,map_one,inv_one,mul_one];exact one_mem _

theorem down (h : Same a m x) (hn : 1 ≤ n) (hl : n ≤ m) (hm : m ≤ 6) :
    Same a n x := Index.down hn hl hm h

theorem mul (hx : Same a n x) (hy : Same a n y) (hn : 1 ≤ n) (hl : n ≤ 6) :
    Same a n (x*y) := by
  have hh := (Index.normal (i:=i) hn hl).conj_mem _ hy x
  have he : a (x*y) * (x*y)⁻¹ = (a x * x⁻¹)*(x*(a y*y⁻¹)*x⁻¹) := by rw [map_mul];group
  rw [Same,he]
  exact mul_mem hx hh

theorem pow (h : Same a n x) (hn : 1 ≤ n) (hl : n ≤ 6) (k : ℕ) :
    Same a n (x^k) := by
  induction k with
  | zero => rw [pow_zero];exact one _ _
  | succ k ih => rw [pow_succ];exact ih.mul h hn hl

end Same

def baseWord (i : Index) (n : ℕ) :=
  if n ≤ 3 then i.b^2 else i.b^4

def tailPower (i : Index) (n : ℕ) :=
  if n = 2 then i.t else if n ≤ 4 then i.t^2 else 1

theorem small_word : ∀ l, ∀ n : Fin 6, 2 ≤ n.val → ∀ k : K l, n.val ≤ dep k →
    let a : K l := if n.val ≤ 3 then w^2 else w^4
    let b : K l := if n.val = 2 then r else if n.val ≤ 4 then r^2 else 1
    k = a^((k.x.val%8)/(if n.val ≤ 3 then 2 else 4)) *
        b^((k.x.val/8)/(if n.val = 2 then 1 else 2)) := by decide +kernel

theorem quiet_deep (hn : 2 ≤ n) (hl : n < 6)
    (hx : Same a (n+1) (baseWord i n)) (hy : Same a (n+1) (tailPower i n)) :
    Quiet a (i.floor n) (i.floor (n+1)) := by
  rintro _ ⟨k,hk,rfl⟩
  have he := small_word i.old ⟨n,hl⟩ hn k ((memH hl.le).mp hk)
  let e := (k.x.val%8)/(if n ≤ 3 then 2 else 4)
  let d := (k.x.val/8)/(if n = 2 then 1 else 2)
  have hh : i.step.inc k = (baseWord i n)^e * (tailPower i n)^d := by
    conv => lhs;rw [he]
    simp only [map_mul,map_pow,apply_ite (⇑i.step.inc),map_one]
    rfl
  change Same a (n+1) (i.step.inc k)
  rw [hh]
  exact (hx.pow (by omega) hl _).mul (hy.pow (by omega) hl _) (by omega) hl

theorem quiet_first (hb : Same a 2 i.b) (hh : Same a 2 i.H) (hz : Same a 2 (i.Z^2))
    (ht : Same a 2 i.t) : Quiet a i.phi (i.floor 2) := by
  rintro ⟨k,s⟩ hx
  have hg (x y : i.N) (h : Same a 2 x) (h' : Same a 2 y) : Same a 2 (x*y) :=
    h.mul h' (by decide) (by decide)
  have hw := phi_word _ k (Index.phi_mem.mp hx)
  change Same a 2 (⟨k,s⟩ : i.N)
  rw [← i.step.form k s]
  apply hg
  · rw [hw]
    simp only [map_mul,map_pow,apply_ite (⇑i.step.inc),map_one]
    apply hg
    · apply hg
      · apply hg
        · split;exact hb;exact Same.one _ _
        exact (hb.pow (by decide) (by decide) 2).pow (by decide) (by decide) _
      exact ht.pow (by decide) (by decide) _
    exact hz.pow (by decide) (by decide) _
  split;exact hh;exact Same.one _ _
end Gruppen2048.Flat.V
