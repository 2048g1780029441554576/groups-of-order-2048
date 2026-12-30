module

public import Gruppen2048.ChainKernUnique

/-! # Von Koordinaten zu angepassten Erzeugern

Zu jedem Koordinatensatz auf Q/Φ und auf Φ gibt es Urbilder, für die alle k-Bits verschwinden. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC

open scoped commutatorElement

theorem p1 {Q : Type} [Group Q] (x : Q) : x^2 ∈ series Q 1 := pow_mem_series x 1

theorem c1 {Q : Type} [Group Q] (x y : Q) : ⁅x,y⁆ ∈ series Q 1 := by
  rw [series_succ]; exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

theorem dbl (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

namespace Std

variable {Q : Type} [Group Q] {A : Q → F} (s : Std Q A)

theorem phi_zero {g : Q → F} (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) : g 1 = 0 := by
  have := hg 1 (one_mem _) 1 (one_mem _); rwa [one_mul,left_eq_add] at this

theorem hom_zero {g : Q → F} (hg : ∀ p q, g (p*q) = g p + g q) {w : Q} (hw : w ∈ series Q 1) : g w = 0 := by
  let K : Subgroup Q := {
    carrier := {x | g x = 0}
    one_mem' := phi_zero (fun p _ q _ => hg p q)
    mul_mem' := fun {x y} hx hy => by change g _ = 0; rw [hg,show g x = 0 from hx,show g y = 0 from hy,add_zero]
    inv_mem' := fun {x} hx => (hom_inv hg x).trans hx }
  have h : series Q 1 ≤ K := by
    rw [series_succ]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x _ y _ => ?_)
    · rintro _ ⟨x,_,rfl⟩
      change g (x^2) = 0; rw [sq,hg]; exact dbl _
    · change g ⁅x,y⁆ = 0
      rw [commutatorElement_def,hg,hg,hg,hom_inv hg,hom_inv hg]
      linear_combination (g x + g y) * (by decide : (2:F) = 0)
  exact h hw

theorem conj_eq {w : Q} (hw : w ∈ series Q 1) (x : Q) :
    x*w*x⁻¹ = if s.a w * s.B x + s.b w * A x = 0 then w else w*s.t := by
  have h1 : x*w*x⁻¹ = ⁅w,x⁆⁻¹*w := by rw [commutatorElement_def]; group
  have t2 : s.t⁻¹ = s.t := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact s.sq_one _ (series_antitone (by decide) s.t_mem))
  rw [h1,s.act w hw]
  split
  · rw [inv_one,one_mul]
  · rw [t2,← s.t_comm]

theorem t1 : s.t ∈ series Q 1 := series_antitone (by decide) s.t_mem

theorem conj_k {w : Q} (hw : w ∈ series Q 1) (x : Q) : s.k (x*w*x⁻¹) = s.k w + (s.a w * s.B x + s.b w * A x) := by
  rw [s.conj_eq hw]
  split
  · rename_i h; rw [h,add_zero]
  · rename_i h
    rw [s.k_mul _ hw _ s.t1,s.k_t,(scalar_cases _).resolve_left h]

theorem conj_other {g : Q → F} (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) (ht : g s.t = 0)
    {w : Q} (hw : w ∈ series Q 1) (x : Q) : g (x*w*x⁻¹) = g w := by
  rw [s.conj_eq hw]
  split
  · rfl
  · rw [hg _ hw _ s.t1,ht,add_zero]

theorem conj_mem' {w : Q} (hw : w ∈ series Q 1) (x : Q) : x*w*x⁻¹ ∈ series Q 1 := (inferInstance : (series Q 1).Normal).conj_mem _ hw x

/-- Quadrat nach Änderung des Urbilds. -/
theorem k_shift (x : Q) {w : Q} (hw : w ∈ series Q 1) : s.k ((x*w)^2) = s.k (x^2) + (s.a w * s.B x + s.b w * A x) := by
  have h1 : (x*w)^2 = (x*w*x⁻¹) * x^2 * w := by simp only [sq]; group
  rw [h1,s.k_mul _ (mul_mem (conj_mem' hw x) (p1 x)) _ hw,s.k_mul _ (conj_mem' hw x) _ (p1 x),s.conj_k hw]
  linear_combination s.k w * (by decide : (2:F) = 0)

/-- Quadrat eines Produkts für eine Linearform, die t nicht sieht. -/
theorem polar {g : Q → F} (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) (ht : g s.t = 0) (x y : Q) :
    g ((x*y)^2) = g (x^2) + g (y^2) + g ⁅x,y⁆ := by
  have h1 : (x*y)^2 = ⁅x,y⁆ * (y * x^2 * y⁻¹) * y^2 := by simp only [commutatorElement_def,sq]; group
  rw [h1,hg _ (mul_mem (c1 x y) (conj_mem' (p1 x) y)) _ (p1 y),hg _ (c1 x y) _ (conj_mem' (p1 x) y),s.conj_other hg ht (p1 x)]
  ring

theorem k_polar (x y : Q) : s.k ((x*y)^2) = s.k (x^2) + s.k (y^2) + s.k ⁅x,y⁆ + (s.C x * A x * s.B y + s.C x * s.B x * A y) := by
  have h1 : (x*y)^2 = ⁅x,y⁆ * (y * x^2 * y⁻¹) * y^2 := by simp only [commutatorElement_def,sq]; group
  rw [h1,s.k_mul _ (mul_mem (c1 x y) (conj_mem' (p1 x) y)) _ (p1 y),s.k_mul _ (c1 x y) _ (conj_mem' (p1 x) y),s.conj_k (p1 x),
    s.a_sq,s.b_sq]
  ring

theorem k_bracket (x y : Q) {v w : Q} (hv : v ∈ series Q 1) (hw : w ∈ series Q 1) :
    s.k ⁅x*v,y*w⁆ = s.k ⁅x,y⁆ + (s.a v * s.B y + s.b v * A y) + (s.a w * s.B x + s.b w * A x) := by
  have h0 := s.k_polar (x*v) (y*w)
  have h1 := s.k_polar x y
  have e : x*v*(y*w) = x*y*((y⁻¹*v*y⁻¹⁻¹)*w) := by group
  have hv' : y⁻¹*v*y⁻¹⁻¹ ∈ series Q 1 := conj_mem' hv _
  rw [e,s.k_shift _ (mul_mem hv' hw),s.k_shift x hv,s.k_shift y hw,h1,s.a_mul _ hv' _ hw,s.b_mul _ hv' _ hw,
    s.conj_other s.a_mul s.a_t hv,s.conj_other s.b_mul s.b_t hv,s.B_mul,s.A_mul,s.A_mul,s.A_mul,s.B_mul,s.B_mul,s.C_mul,
    hom_zero s.A_mul hv,hom_zero s.B_mul hv,hom_zero s.C_mul hv,hom_zero s.A_mul hw,hom_zero s.B_mul hw] at h0
  linear_combination (-1) * h0

theorem k_bracket_zero {x y : Q} (h1 : A x = 0) (h2 : s.B x = 0) (h3 : A y = 0) (h4 : s.B y = 0) : s.k ⁅x,y⁆ = 0 := by
  have := s.k_polar x y
  rw [s.k_sq _ (by rw [s.A_mul,h1,h3,add_zero]) (by rw [s.B_mul,h2,h4,add_zero]),s.k_sq _ h1 h2,s.k_sq _ h3 h4,h1,h2,h3,h4] at this
  simpa using this.symm

end Std

/-- Koordinaten auf Q/Φ und Φ, ohne Wahl von Urbildern. -/
structure Coords {Q : Type} [Group Q] {A : Q → F} (s : Std Q A) (d e : ℕ) where
  X : ℕ → Q → F
  W : ℕ → Q → F
  two : 2 ≤ d
  two' : 2 ≤ e
  X_mul : ∀ i p q, X i (p*q) = X i p + X i q
  X_span : ∀ q, (∀ i < d, X i q = 0) → q ∈ series Q 1
  X_sur : ∀ v : ℕ → F, ∃ q, ∀ i < d, X i q = v i
  W_mul : ∀ m, ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, W m (p*q) = W m p + W m q
  W_t : ∀ m < e, W m s.t = 0
  W_span : ∀ q ∈ series Q 1, (∀ m < e, W m q = 0) → s.k q = 0 → q = 1
  W_sur : ∀ v : ℕ → F, ∃ q ∈ series Q 1, s.k q = 0 ∧ ∀ m < e, W m q = v m
  X0 : ∀ q, X 0 q = A q
  X1 : ∀ q, X 1 q = s.B q
  W0 : ∀ q ∈ series Q 1, W 0 q = s.a q
  W1 : ∀ q ∈ series Q 1, W 1 q = s.b q

theorem Coords.frame {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {d e : ℕ} (c : Coords s d e) (S : ℕ → ℕ) (P : ℕ → ℕ → ℕ)
    (hS : ∀ i < d, S i < 2^e ∧ ∀ q, (∀ j < d, c.X j q = if j = i then 1 else 0) →
      ∀ m < e, c.W m (q^2) = if (S i).testBit m then 1 else 0)
    (hP : ∀ i < d, ∀ j < d, i < j → P i j < 2^e ∧ ∀ p q, (∀ l < d, c.X l p = if l = i then 1 else 0) →
      (∀ l < d, c.X l q = if l = j then 1 else 0) → ∀ m < e, c.W m ⁅p,q⁆ = if (P i j).testBit m then 1 else 0) :
    ∃ f : Frame s d e S P, f.X = c.X ∧ f.W = c.W := by
  have d0 := c.two; have e0 := c.two'
  choose y hy using fun i : ℕ => c.X_sur fun j => if j = i then 1 else 0
  choose w hw1 hwk hw using fun i : ℕ => c.W_sur fun j => if j = i then 1 else 0
  -- Korrekturen mit vorgegebenen a und b
  have cor (u v : F) : ∃ r ∈ series Q 1, s.a r = u ∧ s.b r = v := by
    obtain ⟨r,h1,_,h3⟩ := c.W_sur fun m => if m = 0 then u else v
    exact ⟨r,h1,by rw [← c.W0 r h1,h3 0 (by omega)]; rfl,by rw [← c.W1 r h1,h3 1 (by omega)]; rfl⟩
  let al (i : ℕ) : F := if i = 0 then 0 else if i = 1 then s.k (y 1^2) else s.k ⁅y 1,y i⁆
  let be (i : ℕ) : F := if i = 0 then s.k (y 0^2) else s.k ⁅y 0,y i⁆
  choose r hr ha hb using fun i => cor (al i) (be i)
  have A_y (i) : A (y i) = if 0 = i then 1 else 0 := by rw [← c.X0]; exact hy i 0 (by omega)
  have B_y (i) : s.B (y i) = if 1 = i then 1 else 0 := by rw [← c.X1]; exact hy i 1 (by omega)
  have hx (i) (j) (hj : j < d) : c.X j (y i * r i) = if j = i then 1 else 0 := by
    rw [c.X_mul,Std.hom_zero (c.X_mul j) (hr i),add_zero]; exact hy i j hj
  refine ⟨{
    x := fun i => y i * r i, w := w, X := c.X, W := c.W, X_mul := c.X_mul, X_x := fun i hi j _ => hx j i hi
    X_span := c.X_span, w_mem := fun m _ => hw1 m, W_mul := c.W_mul, W_w := fun m hm l _ => hw l m hm, W_t := c.W_t
    k_w := fun m _ => hwk m, W_span := c.W_span, two := c.two, two' := c.two', X0 := c.X0, X1 := c.X1, W0 := c.W0, W1 := c.W1
    S_eq := fun i hi => (hS i hi).2 _ (hx i), P_eq := fun i hi j hj h => (hP i hi j hj h).2 _ _ (hx i) (hx j)
    S_lt := fun i hi => (hS i hi).1, P_lt := fun i hi j hj h => (hP i hi j hj h).1
    S_k := ?_, P_k := ?_ },rfl,rfl⟩
  · intro i _
    rw [s.k_shift _ (hr i),ha,hb,A_y,B_y]
    rcases i with _ | _ | i
    · simp [al,be,dbl]
    · simp [al,be,dbl]
    · have := s.k_sq (y (i+1+1)) (by rw [A_y]; simp) (by rw [B_y]; simp)
      rw [this]; simp
  · intro i _ j _ hij
    rw [s.k_bracket _ _ (hr i) (hr j),ha,hb,ha,hb,A_y,B_y,A_y,B_y]
    rcases i with _ | _ | i
    · rcases j with _ | _ | j
      · omega
      · simp [al,be,dbl]
      · simp [al,be,dbl]
    · rcases j with _ | _ | j
      · omega
      · omega
      · simp [al,be,dbl]
    · rcases j with _ | _ | j
      · omega
      · omega
      · rw [s.k_bracket_zero (by rw [A_y]; simp) (by rw [B_y]; simp) (by rw [A_y]; simp) (by rw [B_y]; simp)]
        simp

end Gruppen2048.Chain.Two
