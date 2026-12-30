module
public import Gruppen2048.FlatVExtract

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open LastPair ThirdSingle
variable {N G : Type} [Group N] [Group G]

def Quiet (a : N →* N) (D E : Subgroup N) :=
  ∀ x ∈ D, a x * x⁻¹ ∈ E

theorem surround {x y : G} {D : Subgroup G} (h : x ∈ D)
    (hy : ⁅x,y⁆ ∈ D) : y*x*y⁻¹ ∈ D := by
  rw [show y*x*y⁻¹ = ⁅x,y⁆⁻¹ * x by rw [commutatorElement_def];group]
  exact mul_mem (inv_mem hy) h

theorem Stamp.bracket {j : N →* G} {g : G} {s : Step N}
    (h : Stamp j g s) (x : N) : ⁅g,j x⁆ = j (s.α x * x⁻¹) := by
  rw [commutatorElement_def,h.push,mul_inv_cancel_right,map_mul,map_inv]

theorem Triple.br {D E : Subgroup N} (p : Triple N) (hle : E ≤ D)
    (h : ∀ x ∈ D, ∀ y, ⁅x,y⁆ ∈ E)
    (hr : Quiet p.r.α D E) (hs : Quiet p.s.α D E) (ht : Quiet p.t.α D E)
    (x : N) (hx : x ∈ D) (g : p.M) : ⁅p.inc x,g⁆ ∈ E.map p.inc := by
  let R (y : p.M) := ∀ a ∈ D, ⁅p.inc a,y⁆ ∈ E.map p.inc
  have one : R 1 := fun a _ => by rw [commutatorElement_one_right];exact one_mem _
  have mul {y z : p.M} (hy : R y) (hz : R z) : R (y*z) := by
    intro a ha
    have hh : y*⁅p.inc a,z⁆*y⁻¹ ∈ E.map p.inc := by
      apply surround (hz a ha)
      obtain ⟨k,hk,hk'⟩ := hz a ha
      rw [← hk'];exact hy k (hle hk)
    rw [commutatorElement_mul_right_eq_mul_conj]
    simpa only [mul_assoc] using mul_mem (hy a ha) hh
  have opt {s : Step N} {y : p.M} (u : Stamp p.inc y s) (v : Quiet s.α D E)
      (b : Bool) : R (if b then y else 1) := by
    cases b
    · exact one
    intro a ha
    change ⁅p.inc a,y⁆ ∈ _
    rw [← commutatorElement_inv,u.bracket]
    exact inv_mem (show p.inc (s.α a * a⁻¹) ∈ E.map p.inc from ⟨_,v a ha,rfl⟩)
  obtain ⟨a,l,m,n,rfl⟩ := p.all g
  have ha : R (p.inc a) := fun b hb => ⟨_,h b hb a,map_commutatorElement _ _ _⟩
  exact mul (mul (mul ha (opt p.own.one hr l)) (opt p.own.two hs m)) (opt p.own.three ht n) x hx

theorem Triple.advance {D E : Subgroup N} (p : Triple N) (n : ℕ)
    (h₀ : series p.M n ≤ D.map p.inc) (hle : E ≤ D)
    (hq : ∀ x ∈ D, x^2 ∈ E) (h : ∀ x ∈ D, ∀ y, ⁅x,y⁆ ∈ E)
    (hr : Quiet p.r.α D E) (hs : Quiet p.s.α D E) (ht : Quiet p.t.α D E) :
    series p.M (n+1) ≤ E.map p.inc := by
  apply (generated _).mpr
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨x,hx,rfl⟩ := h₀ ha
    exact ⟨_,hq x hx,map_pow _ _ _⟩
  rintro ⟨a,ha⟩ g
  obtain ⟨x,hx,rfl⟩ := h₀ ha
  exact p.br hle h hr hs ht x hx g

theorem Triple.first {D : Subgroup N} (p : Triple N)
    (u : N →* Multiplicative F) (hu : ∀ x, u x = 1 ↔ x ∈ D)
    (hr : ∀ x, u (p.r.α x) = u x) (hs : ∀ x, u (p.s.α x) = u x)
    (ht : ∀ x, u (p.t.α x) = u x)
    (h₁ : p.r.q ∈ D) (h₂ : p.s.q ∈ D) (h₃ : p.t.q ∈ D)
    (hd : p.d ∈ D) (he : p.e ∈ D) (hf : p.f ∈ D) :
    series p.M 1 ≤ D.map p.inc := by
  let T := Multiplicative F × Binary.V 3
  let j : N →* T := u.prod 1
  let lift (k : Fin 3) : T := (1,Multiplicative.ofAdd (axes k))
  have sqT (x : T) : x*x = 1 := by
    exact Prod.ext (congrArg Multiplicative.ofAdd (show x.1.toAdd + x.1.toAdd = 0 by
      rcases casesF x.1.toAdd with h|h <;> rw [h] <;> decide +kernel))
      (congrArg Multiplicative.ofAdd (Third.twice x.2.toAdd))
  have ann {x : N} (hx : x ∈ D) : j x = 1 := Prod.ext ((hu x).mpr hx) rfl
  have st {s : Step N} (k) (hq : s.q ∈ D) (ha : ∀ x, u (s.α x) = u x) :
      Stamp j (lift k) s := by
    refine ⟨(sqT _).trans (ann hq).symm,fun x => ?_⟩
    rw [mul_comm,show j (s.α x) = j x from Prod.ext (ha x) rfl]
  have fit : p.Fits j (lift 0) (lift 1) (lift 2) :=
    ⟨st _ h₁ hr,st _ h₂ hs,st _ h₃ ht,by simp [ann hd,commutatorElement_def,mul_comm,mul_left_comm,mul_assoc],
      by simp [ann he,commutatorElement_def,mul_comm,mul_left_comm,mul_assoc],
      by simp [ann hf,commutatorElement_def,mul_comm,mul_left_comm,mul_assoc]⟩
  have hk : series p.M 1 ≤ fit.hom.ker := by
    apply (generated _).mpr
    constructor
    · intro a;rw [MonoidHom.mem_ker,sq,map_mul];exact sqT _
    intro a g
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_def]
    simp [mul_comm,mul_left_comm,mul_assoc]
  intro a ha
  have hv : fit.hom a = 1 := hk ha
  obtain ⟨x,l,m,n,rfl⟩ := p.all a
  simp only [map_mul,fit.base,apply_ite (⇑fit.hom),fit.xval,fit.yval,fit.zval,map_one] at hv
  have hw := congrArg Prod.snd hv
  have bits : ∀ l m n : Bool, (if l then axes 0 else 0) + (if m then axes 1 else 0) +
      (if n then axes 2 else 0) = 0 → l = false ∧ m = false ∧ n = false := by
    decide +kernel
  obtain ⟨rfl,rfl,rfl⟩ := bits l m n (by
    have ke : (0 : Vec 3) + (if l then axes 0 else 0) + (if m then axes 1 else 0) +
        (if n then axes 2 else 0) = 0 := by
      cases l <;> cases m <;> cases n <;> exact hw
    rwa [zero_add] at ke)
  simp only [Bool.false_eq_true,↓reduceIte,mul_one] at hv ⊢
  exact ⟨x,(hu _).mp (congrArg Prod.fst hv),rfl⟩
end Gruppen2048.Flat.V
