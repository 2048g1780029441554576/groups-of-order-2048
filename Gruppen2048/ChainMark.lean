module

public import Gruppen2048.ChainExist
public import Gruppen2048.CubicIntrinsic
public import Gruppen2048.Conjugacy

/-! # Marken und die lineare Wirkung

Die Anzahl der Typen in Fall I ist die Anzahl der Bahnen einer Gruppe auf Paaren
aus linearen Marken und Klassen quadratischer Formen. -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec F Pair diag bil columns pol)
open Gruppen2048.Binary.Third (Covec Coeffs First toField changeCoeffs)

variable {d k : ℕ}

/-- Basiswechsel im Anteil K, zusammen mit b ↦ b + sC. -/
@[ext] structure Turn (k : ℕ) where
  A : First k
  x : Vec k
  s : F

namespace Turn

instance : Mul (Turn k) := ⟨fun a b => ⟨a.A * b.A,a.A b.x + a.x,a.s + b.s⟩⟩
instance : One (Turn k) := ⟨⟨1,0,0⟩⟩
instance : Inv (Turn k) := ⟨fun a => ⟨a.A⁻¹,a.A⁻¹ a.x,a.s⟩⟩

theorem mul_A (a b : Turn k) : (a*b).A = a.A * b.A := rfl
theorem mul_x (a b : Turn k) : (a*b).x = a.A b.x + a.x := rfl
theorem mul_s (a b : Turn k) : (a*b).s = a.s + b.s := rfl

instance : Group (Turn k) := Group.ofLeftAxioms
  (fun a b c => Turn.ext (mul_assoc _ _ _) (by
    change a.A (b.A c.x) + (a.A b.x + a.x) = a.A (b.A c.x + b.x) + a.x
    rw [map_add,add_assoc]) (add_assoc _ _ _))
  (fun a => Turn.ext (one_mul _) (by change a.x + 0 = a.x; rw [add_zero]) (zero_add _))
  (fun a => Turn.ext (inv_mul_cancel _) (by change a.A⁻¹ a.x + a.A⁻¹ a.x = 0; exact vec_twice _)
    (CharTwo.add_self_eq_zero _))

instance : Finite (Turn k) := by
  have := Binary.finite_basis k
  exact Finite.of_injective (fun a : Turn k => (a.A,a.x,a.s)) (by
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact Turn.ext h.1 h.2.1 h.2.2)

end Turn

/-- Lineare Marken: C, b, τ, μ und die quadratische Abbildung q. -/
@[ext] structure Mark (d k : ℕ) where
  C : Covec d
  b : Covec d
  tau : Covec d
  mu : Vec d →ₗ[F] Vec k →ₗ[F] F
  q : Vec d → Vec k

namespace Mark

variable (M : Mark d k)

def Q (v : Vec d) : F := (M.b v + M.C v) * M.b v

/-- Die Polarform von Q. -/
def Qpol (x v : Vec d) : F := (M.b x + M.C x) * M.b v + (M.b v + M.C v) * M.b x

def still : Submodule F (Vec d) := LinearMap.ker M.mu

/-- Die kubische Bedingung an o. -/
def Law (o : Coeffs d) : Prop := ∀ x v,
  M.C x * toField (diag o v) + (1 + M.C v) * toField (pol (diag o) x v) + M.tau x * M.Q v + M.tau v * M.Qpol x v
    + M.mu x (M.q v) + M.mu v (pol M.q x v) = 0

structure Good : Prop where
  quad : ∃ a : Pair d → Vec k, diag a = M.q
  law : ∃ o, M.Law o
  free : ∀ (a : F) (U : Vec k →ₗ[F] F), (∀ v, a * M.Q v + U (M.q v) = 0) → a = 0 ∧ U = 0

/-- Die Verschiebungen der letzten Schicht. -/
def slack : Submodule F (Coeffs d) where
  carrier := {c | ∃ (U : Vec k →ₗ[F] F) (m : Covec d), ∀ v ∈ M.still,
    toField (diag c v) = U (M.q v) + m v + M.C v * m v}
  zero_mem' := ⟨0,0,fun v _ => by
    rw [Binary.Third.diag_zero,map_zero]; simp⟩
  add_mem' := by
    rintro a b ⟨U,m,h⟩ ⟨V,n,h'⟩
    refine ⟨U+V,m+n,fun v hv => ?_⟩
    rw [Binary.Third.diag_add,map_add,h v hv,h' v hv]
    simp only [LinearMap.add_apply]; ring
  smul_mem' := by
    rintro t a ⟨U,m,h⟩
    rcases dich t with e | e
    · rw [e,zero_smul]
      exact ⟨0,0,fun v _ => by rw [Binary.Third.diag_zero,map_zero]; simp⟩
    · rw [e,one_smul]; exact ⟨U,m,h⟩

/-- Die Wirkung von GL(V) und den Wechseln in K. -/
instance : SMul (First d × Turn k) (Mark d k) := ⟨fun g M =>
  { C := M.C.comp g.1.symm.toLinearMap
    b := (M.b + g.2.s • M.C).comp g.1.symm.toLinearMap
    tau := (M.tau + M.mu.flip (g.2.A.symm g.2.x)).comp g.1.symm.toLinearMap
    mu := (M.mu.compl₂ g.2.A.symm.toLinearMap).comp g.1.symm.toLinearMap
    q := fun v => g.2.A (M.q (g.1.symm v)) + M.Q (g.1.symm v) • g.2.x }⟩

variable (g : First d × Turn k)

theorem smul_C (v : Vec d) : (g • M).C v = M.C (g.1.symm v) := rfl
theorem smul_b (v : Vec d) : (g • M).b v = M.b (g.1.symm v) + g.2.s * M.C (g.1.symm v) := rfl
theorem smul_tau (v : Vec d) : (g • M).tau v = M.tau (g.1.symm v) + M.mu (g.1.symm v) (g.2.A.symm g.2.x) := rfl
theorem smul_mu (v : Vec d) (w : Vec k) : (g • M).mu v w = M.mu (g.1.symm v) (g.2.A.symm w) := rfl
theorem smul_q (v : Vec d) : (g • M).q v = g.2.A (M.q (g.1.symm v)) + M.Q (g.1.symm v) • g.2.x := rfl

theorem smul_Q (v : Vec d) : (g • M).Q v = M.Q (g.1.symm v) := by
  simp only [Q,smul_b,smul_C]
  generalize M.b _ = a; generalize M.C _ = b; generalize g.2.s = c
  revert a b c; decide

theorem smul_Qpol (x v : Vec d) : (g • M).Qpol x v = M.Qpol (g.1.symm x) (g.1.symm v) := by
  simp only [Qpol,smul_b,smul_C]
  generalize M.b _ = a; generalize M.C _ = b; generalize g.2.s = c
  generalize M.b _ = a'; generalize M.C _ = b'
  revert a b c a' b'; decide

instance : MulAction (First d × Turn k) (Mark d k) where
  one_smul M := Mark.ext rfl (LinearMap.ext fun v => by
      rw [smul_b]; change M.b v + 0 * M.C v = _; rw [zero_mul,add_zero])
    (LinearMap.ext fun v => by
      rw [smul_tau]; change M.tau v + M.mu v (0 : Vec k) = _; rw [map_zero,add_zero])
    rfl (funext fun v => by
      rw [smul_q]; change M.q v + M.Q v • (0 : Vec k) = _; rw [smul_zero,add_zero])
  mul_smul g h M := Mark.ext rfl (LinearMap.ext fun v => by
      rw [smul_b,smul_b,smul_b,smul_C]
      change M.b (h.1.symm (g.1.symm v)) + (g.2.s + h.2.s) * M.C (h.1.symm (g.1.symm v)) = _
      ring)
    (LinearMap.ext fun v => by
      rw [smul_tau,smul_tau,smul_tau,smul_mu]
      change M.tau (h.1.symm (g.1.symm v)) + M.mu (h.1.symm (g.1.symm v))
        (h.2.A.symm (g.2.A.symm (g.2.A h.2.x + g.2.x))) = _
      rw [map_add,map_add,map_add,LinearEquiv.symm_apply_apply,add_assoc])
    rfl (funext fun v => by
      rw [smul_q,smul_q,smul_q,smul_Q]
      change g.2.A (h.2.A (M.q (h.1.symm (g.1.symm v)))) + M.Q (h.1.symm (g.1.symm v)) • (g.2.A h.2.x + g.2.x) = _
      rw [map_add,map_smul,smul_add,add_assoc])

theorem smul_still (v : Vec d) : v ∈ (g • M).still ↔ g.1.symm v ∈ M.still := by
  constructor
  · intro h
    refine LinearMap.ext fun w => ?_
    have := LinearMap.congr_fun (show (g • M).mu v = 0 from h) (g.2.A w)
    rwa [smul_mu,LinearEquiv.symm_apply_apply] at this
  · intro h
    refine LinearMap.ext fun w => ?_
    rw [smul_mu,show M.mu (g.1.symm v) = 0 from h]; rfl

theorem diag_change (P : First d) (c : Coeffs d) (v : Vec d) :
    diag (changeCoeffs P 1 c) v = diag c (P.symm v) := Binary.Third.changeColumns_apply P 1 c v

variable {M}

theorem good_smul (h : M.Good) : (g • M).Good := by
  obtain ⟨⟨a,ha⟩,⟨o,ho⟩,hf⟩ := h
  have hp : ∀ x v, pol (g • M).q x v = g.2.A (pol M.q (g.1.symm x) (g.1.symm v)) + M.Qpol (g.1.symm x) (g.1.symm v) • g.2.x := by
    intro x v
    simp only [pol,smul_q,map_add,map_sub]
    have e : M.Q (g.1.symm x + g.1.symm v) = M.Q (g.1.symm x) + M.Q (g.1.symm v) + M.Qpol (g.1.symm x) (g.1.symm v) := by
      simp only [Q,Qpol,map_add]; ring
    rw [e,add_smul,add_smul]; abel
  have hpp : ∀ x y z, pol M.q (x+y) z = pol M.q x z + pol M.q y z := by
    intro x y z; rw [← ha]; exact Binary.pol_diag_add a x y z
  refine ⟨⟨columns (g • M).q,Binary.reconstruct _ ?_ ?_⟩,⟨changeCoeffs g.1 1 o,?_⟩,?_⟩
  · rw [smul_q,map_zero,← ha]
    have : diag a 0 = 0 := by simp [diag,bil]
    rw [this,map_zero,Q,map_zero,mul_zero,zero_smul,add_zero]
  · intro x y z
    rw [hp,hp,hp,map_add,hpp]
    have : M.Qpol (g.1.symm x + g.1.symm y) (g.1.symm z) = M.Qpol (g.1.symm x) (g.1.symm z) + M.Qpol (g.1.symm y) (g.1.symm z) := by
      simp only [Qpol,map_add]; ring
    rw [this,map_add,add_smul]; abel
  · intro x v
    have h := ho (g.1.symm x) (g.1.symm v)
    have e : pol (diag (changeCoeffs g.1 1 o)) x v = pol (diag o) (g.1.symm x) (g.1.symm v) := by
      simp only [pol,diag_change,map_add]
    rw [e,hp,diag_change,smul_C,smul_C,smul_Q,smul_Qpol,smul_tau,smul_tau,smul_mu,smul_mu,smul_q]
    rw [map_add,map_add,map_add,map_add,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
      map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linear_combination h + (M.mu (g.1.symm x) (g.2.A.symm g.2.x) * M.Q (g.1.symm v)
      + M.mu (g.1.symm v) (g.2.A.symm g.2.x) * M.Qpol (g.1.symm x) (g.1.symm v)) * two_eq
  · intro t U h
    have h1 := hf (t + U g.2.x) (U.comp g.2.A.toLinearMap) (fun v => by
      have := h (g.1 v)
      rw [smul_Q,smul_q,LinearEquiv.symm_apply_apply,map_add,map_smul,smul_eq_mul] at this
      change _ + U (g.2.A (M.q v)) = 0
      linear_combination this)
    have h2 : U = 0 := by
      refine LinearMap.ext fun w => ?_
      have := LinearMap.congr_fun h1.2 (g.2.A.symm w)
      change U (g.2.A (g.2.A.symm w)) = 0 at this
      rwa [LinearEquiv.apply_symm_apply] at this
    refine ⟨?_,h2⟩
    have := h1.1
    rwa [h2,LinearMap.zero_apply,add_zero] at this

theorem slack_smul (c : Coeffs d) : changeCoeffs g.1 1 c ∈ (g • M).slack ↔ c ∈ M.slack := by
  constructor
  · rintro ⟨U,m,h⟩
    refine ⟨U.comp g.2.A.toLinearMap,m.comp g.1.toLinearMap + U g.2.x • M.b,fun v hv => ?_⟩
    have h1 := h (g.1 v) ((M.smul_still g _).mpr (by rwa [LinearEquiv.symm_apply_apply]))
    rw [diag_change,smul_q,smul_C,LinearEquiv.symm_apply_apply,map_add,map_smul,smul_eq_mul] at h1
    rw [h1]
    change _ = U (g.2.A (M.q v)) + (m (g.1 v) + U g.2.x * M.b v) + M.C v * (m (g.1 v) + U g.2.x * M.b v)
    have sqr : ∀ y : F, y * y = y := by decide
    simp only [Q]
    linear_combination U g.2.x * sqr (M.b v)
  · rintro ⟨U,m,h⟩
    refine ⟨U.comp g.2.A.symm.toLinearMap,m.comp g.1.symm.toLinearMap + U (g.2.A.symm g.2.x) • M.b.comp g.1.symm.toLinearMap,fun v hv => ?_⟩
    have h1 := h _ ((M.smul_still g _).mp hv)
    rw [diag_change,h1,smul_q,smul_C]
    change _ = U (g.2.A.symm (g.2.A (M.q (g.1.symm v)) + M.Q (g.1.symm v) • g.2.x)) + (m (g.1.symm v) + U (g.2.A.symm g.2.x) * M.b (g.1.symm v))
      + M.C (g.1.symm v) * (m (g.1.symm v) + U (g.2.A.symm g.2.x) * M.b (g.1.symm v))
    rw [map_add,map_add,map_smul,map_smul,LinearEquiv.symm_apply_apply,smul_eq_mul]
    have sqr : ∀ y : F, y * y = y := by decide
    simp only [Q]
    linear_combination -U (g.2.A.symm g.2.x) * sqr (M.b (g.1.symm v))
      - (M.C (g.1.symm v) * M.b (g.1.symm v) * U (g.2.A.symm g.2.x) + M.b (g.1.symm v) * U (g.2.A.symm g.2.x)) * two_eq

end Mark

end Gruppen2048.Chain
