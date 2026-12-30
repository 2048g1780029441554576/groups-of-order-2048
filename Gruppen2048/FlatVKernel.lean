module
public import Gruppen2048.FlatVDouble
public import Gruppen2048.FlatVSplit

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
structure Index where
  old : I
  rho : Bool
  eps : Bool
  deriving DecidableEq

def tau (c : Bool) {i : I} (x : K i) : K i :=
  if c && x.x.val.testBit 0 then v*x else x

theorem tau_gen : ∀ i c, ∀ x : K i, ∀ j,
    tau c (x * gen j) = tau c x * tau c (gen j) := by decide +kernel

theorem tau_terms : ∀ i c, tau c (1 : K i) = 1 ∧ tau c (v : K i) = v ∧
    tau c (z : K i) = z ∧ tau c (w : K i) = (if c then v else 1) * w ∧
    ∀ x : K i, tau c (tau c x) = x := by decide +kernel

namespace Index

def alpha (i : Index) : K i.old →* K i.old where
  toFun := tau i.rho
  map_one' := (tau_terms _ _).1
  map_mul' x y := by
    induction y using ind with
    | h => rw [mul_one,(tau_terms _ _).1,mul_one]
    | step y ih j => rw [← mul_assoc,tau_gen,tau_gen,ih,mul_assoc]

def step (i : Index) : Step (K i.old) where
  α := i.alpha
  q := if i.eps then v else 1
  fix := by split; exact (tau_terms _ _).2.1; exact map_one _
  cross x := by
    change tau i.rho (tau i.rho x) * _ = _
    rw [(tau_terms _ _).2.2.2.2]
    split
    · exact (validCenter _ x).1.symm
    rw [mul_one,one_mul]

abbrev N (i : Index) := i.step.M

def b (i : Index) := i.step.inc w
def t (i : Index) := i.step.inc r
def Z (i : Index) := i.step.inc z
def W (i : Index) := i.step.inc v
def H (i : Index) := i.step.top

theorem size (i : Index) : Nat.card i.N = 256 := by
  let e : K i.old ≃ Fin 128 := ⟨K.x,K.mk,fun _ => rfl,fun _ => rfl⟩
  rw [N,Step.card,Nat.card_congr e,Nat.card_fin]

end Index

variable {G : Type} [Group G] {p : Frame G 6}

structure Entry (p : Frame G 6) (d : Rad p) (i : Index) where
  j : i.N →* G
  inj : Function.Injective j
  jb : j i.b = p.w
  jZ : j i.Z = p.z
  jH : j i.H = d.h

variable [Finite G]

theorem entry (p : Frame G 6) (d : Rad p) : ∃ i, Nonempty (Entry p d i) := by
  obtain ⟨l,⟨s⟩⟩ := spine p
  obtain ⟨ρ,hρ⟩ := p.top_power (w4 p).1 (w4 p).2 (d.pair₅ p.hw)
  obtain ⟨ε,hε⟩ := p.top_power (w4 p).1 (w4 p).2 d.sq₅
  let i : Index := ⟨l,decide (ρ = 1),decide (ε = 1)⟩
  have hs : d.h*d.h = s.j i.step.q := by
    rw [← sq,hε]
    change _ = s.j (if decide (ε = 1) then v else 1)
    fin_cases ε <;> simp
  have ht (x : K i.old) : d.h * s.j x = s.j (i.step.α x) * d.h := by
    have hh : (MulAut.conj d.h).toMonoidHom.comp s.j = s.j.comp i.alpha := by
      apply detect
      · change d.h * s.j w * d.h⁻¹ = s.j (tau i.rho w)
        rw [s.jw,(tau_terms _ _).2.2.2.1,map_mul,s.jw]
        have hv : s.j (if i.rho then v else 1) = ⁅d.h,p.w⁆ := by
          rw [hρ]
          change s.j (if decide (ρ = 1) then v else 1) = _
          fin_cases ρ <;> simp
        rw [hv,commutatorElement_def,inv_mul_cancel_right]
      change d.h * s.j z * d.h⁻¹ = s.j (tau i.rho z)
      rw [(tau_terms _ _).2.2.1,s.jz,d.hz.eq,mul_inv_cancel_right]
    exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hh x)
  refine ⟨i,⟨⟨i.step.extend s.j d.h hs ht,
    i.step.extend_inj s.j d.h hs ht s.inj (s.outside d),?_,?_,?_⟩⟩⟩
  · rw [Index.b,Step.extend_inc,s.jw]
  · rw [Index.Z,Step.extend_inc,s.jz]
  rw [Index.H,Step.extend_top]

end Gruppen2048.Flat.V
