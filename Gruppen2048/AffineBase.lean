module

public import Gruppen2048.ScalarUpper
public import Gruppen2048.ScalarLower
import Mathlib.Tactic.Abel

/-!
# Affine quadratische Polynome mit ausgezeichneter Linearform

Die beiden Niveaus der Linearform sind parallele affine Räume. Auf ihnen
ergeben sich zwei quadratische Polynome mit derselben Polarform. Bei einem
Koordinatenwechsel darf man die beiden Niveaus vertauschen und unabhängig
voneinander verschieben. Ihr linearer Basiswechsel ist gemeinsam.
-/

@[expose] public section

namespace Gruppen2048.Binary.AffineScalar

variable {d n : ℕ}

structure Data (d : ℕ) where
  lam : Vec d →ₗ[F] F
  nonzero : lam ≠ 0
  q : Scalar d
  eps : F

instance (d : ℕ) : Finite (Data d) := by
  let f : Data d → (Vec d → F) × Scalar d × F := fun p => (p.lam, p.q, p.eps)
  apply Finite.of_injective f
  rintro ⟨l,h,q,c⟩ ⟨l',h',q',c'⟩ hh
  simp only [f, Prod.mk.injEq] at hh
  obtain ⟨hl, rfl, rfl⟩ := hh
  have he : l = l' := LinearMap.ext (congrFun hl)
  subst l'
  rfl

def Related (p r : Data d) : Prop :=
  ∃ (g : Vec d ≃ₗ[F] Vec d) (v : Vec d), (∀ x, p.lam x = r.lam (g x)) ∧
    ∀ x, p.q.val x + p.eps = r.q.val (g x + v) + r.eps

def relation (d : ℕ) : Setoid (Data d) where
  r := Related
  iseqv := {
    refl := fun p => ⟨LinearEquiv.refl _ _, 0, fun _ => rfl, fun x => by simp⟩
    symm := by
      rintro p r ⟨g, v, h, k⟩
      refine ⟨g.symm, -g.symm v, fun x => by rw [h, g.apply_symm_apply], ?_⟩
      intro x
      rw [k, map_add, map_neg, g.apply_symm_apply, g.apply_symm_apply, neg_add_cancel_right]
    trans := by
      rintro p r s ⟨g, v, h, k⟩ ⟨a, w, l, j⟩
      refine ⟨g.trans a, a v + w, fun x => (h x).trans (l _), ?_⟩
      intro x
      rw [k, j, map_add, add_assoc, LinearEquiv.trans_apply]
  }

abbrev Types (d : ℕ) := Quotient (relation d)
def orbit (p : Data d) : Types d := Quotient.mk _ p

theorem orbit_eq (p r : Data d) : orbit p = orbit r ↔ Related p r := Quotient.eq

theorem bit : ∀ a : F, a = 0 ∨ a = 1 := by decide
theorem bit_one {a : F} (h : a ≠ 0) : a = 1 := (bit a).resolve_left h
theorem twice : ∀ a : F, a + a = 0 := by decide

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

def norm (f : U → F) (x : U) : F := f x - f 0
def B (f : U → F) := polar (norm f)

theorem B_eval (f : U → F) (x y : U) : B f x y = f (x+y) - f x - f y + f 0 := by
  unfold B polar norm
  abel

theorem B_symm (f : U → F) (x y : U) : B f x y = B f y x := by
  rw [B_eval, B_eval, add_comm x y, sub_right_comm]

@[simp] theorem B_zero (f : U → F) (x : U) : B f x 0 = 0 := by simp [B, polar, norm]
@[simp] theorem B_zero_left (f : U → F) (x : U) : B f 0 x = 0 := by simp [B, polar, norm]

theorem f_add (f : U → F) (x y : U) :
    f (x+y) = norm f x + f y + B f x y := by
  rw [B_eval, norm]
  abel

theorem norm_add (f : U → F) (x y : U) :
    norm f (x+y) = norm f x + norm f y + B f x y := by
  rw [B, polar, ← sub_add_eq_sub_sub, add_sub_cancel]

theorem B_const (f : U → F) (c : F) (x y : U) :
    B (fun z => f z + c) x y = B f x y := by
  simp only [B_eval]
  abel

structure Sheets (U : Type) [AddCommGroup U] where
  f : F → U → F
  same : ∀ b x y, B (f b) x y = B (f 0) x y
  bil : ∀ x y z, B (f 0) (x+y) z = B (f 0) x z + B (f 0) y z

variable [Module F U] [Module F V] [Module F W]

theorem B_affine {f : V → F} (hf : ∀ x y z, B f (x+y) z = B f x z + B f y z)
    (g : U →ₗ[F] V) (v : V) (x y : U) :
    B (fun u => f (g u + v)) x y = B f (g x) (g y) := by
  rw [B_eval, map_add, map_zero, zero_add, f_add f _ v, f_add f _ v,
    f_add f _ v, hf, norm_add]
  abel

namespace Sheets

def Rel (p : Sheets U) (r : Sheets V) : Prop :=
  ∃ (a : F) (g : U ≃ₗ[F] V) (v : F → V),
    ∀ b x, p.f b x = r.f (b+a) (g x + v b)

variable {p : Sheets U} {r : Sheets V} {s : Sheets W}

theorem Rel.refl (p : Sheets U) : Rel p p :=
  ⟨0, LinearEquiv.refl _ _, fun _ => 0, fun b x => by simp⟩

theorem Rel.symm (h : Rel p r) : Rel r p := by
  obtain ⟨a, g, v, h⟩ := h
  refine ⟨-a, g.symm, fun b => -g.symm (v (b + -a)), ?_⟩
  intro b x
  rw [h, map_add, map_neg, g.apply_symm_apply, g.apply_symm_apply,
    neg_add_cancel_right, neg_add_cancel_right]

theorem Rel.trans (h : Rel p r) (k : Rel r s) : Rel p s := by
  obtain ⟨a, g, v, h⟩ := h
  obtain ⟨c, l, w, k⟩ := k
  refine ⟨a+c, g.trans l, fun b => l (v b) + w (b+a), ?_⟩
  intro b x
  rw [h, k, map_add, add_assoc, add_assoc, LinearEquiv.trans_apply]

def pull (p : Sheets U) (g : V →ₗ[F] U) (c : F → F) : Sheets V where
  f b z := p.f b (g z) + c b
  same b x y := by
    have hh (i : F) : B (fun z => p.f i (g z)) x y = B (p.f 0) (g x) (g y) := by
      rw [← p.same i]
      simp only [B_eval, map_add, map_zero]
    rw [B_const (fun z => p.f b (g z)), B_const (fun z => p.f 0 (g z)), hh, hh]
  bil x y z := by
    have hh (u : V) : B (fun z => p.f 0 (g z) + c 0) u z = B (p.f 0) (g u) (g z) := by
      rw [B_const (fun w => p.f 0 (g w))]
      simp only [B_eval, map_add, map_zero]
    rw [hh, hh, hh, map_add, p.bil]

theorem pull_rel (p : Sheets U) (g : V ≃ₗ[F] U) : Rel (p.pull g.toLinearMap 0) p :=
  ⟨0, g, fun _ => 0, fun b x => by simp [pull]⟩

def Flat (p : Sheets U) : Prop := ∀ x y, B (p.f 0) x y = 0

def Rad (p : Sheets U) (x : U) : Prop := ∀ y, B (p.f 0) x y = 0

def Agree (p : Sheets U) : Prop :=
  ∀ x, p.Rad x → ∀ b c, norm (p.f b) x = norm (p.f c) x

open ScalarLower (sign)
def balance [Fintype U] (f : U → F) := ∑ x, sign (f x)

variable [Fintype U] [Fintype V] [Fintype W]

def Same (p : Sheets U) (r : Sheets V) : Prop :=
  Nat.card {x // p.Rad x} = Nat.card {x // r.Rad x} ∧ (p.Agree ↔ r.Agree) ∧
    ∃ a : F, ∀ b, balance (p.f b) = balance (r.f (b+a))

omit [Module F U] [Module F V] in
theorem Same.symm (h : Same p r) : Same r p := by
  obtain ⟨j, k, a, l⟩ := h
  exact ⟨j.symm, k.symm, -a, fun b => by rw [l, neg_add_cancel_right]⟩

omit [Module F U] [Module F V] [Module F W] in
theorem Same.trans (h : Same p r) (k : Same r s) : Same p s := by
  obtain ⟨j, k', a, l⟩ := h
  obtain ⟨u, w, c, m⟩ := k
  exact ⟨j.trans u, k'.trans w, a+c, fun b => by rw [l, m, add_assoc]⟩

theorem Rel.same (h : Rel p r) : Same p r := by
  obtain ⟨a, g, v, h⟩ := h
  have hp (x y) : B (p.f 0) x y = B (r.f 0) (g x) (g y) := by
    rw [funext (h 0), ← r.same (0+a)]
    exact B_affine (g := g.toLinearMap) (f := r.f (0+a)) (v := v 0)
      (by intros; rw [r.same (0+a), r.same (0+a), r.same (0+a), r.bil]) x y
  have hr (x) : p.Rad x ↔ r.Rad (g x) := by
    unfold Rad
    rw [g.surjective.forall]
    simp only [hp]
  have hn (x) (hx : p.Rad x) (b) : norm (p.f b) x = norm (r.f (b+a)) (g x) := by
    rw [norm, h, h, map_zero, zero_add, f_add (r.f (b+a)), r.same, (hr x).mp hx, add_zero, add_sub_cancel_right]
  refine ⟨Nat.card_congr (g.toEquiv.subtypeEquiv hr), ?_, a, ?_⟩
  · constructor
    · intro k y hy b c
      obtain ⟨x, rfl⟩ := g.surjective y
      have hx := (hr x).mpr hy
      obtain ⟨i, rfl⟩ := (Equiv.addRight a).surjective b
      obtain ⟨j, rfl⟩ := (Equiv.addRight a).surjective c
      exact (hn x hx i).symm.trans ((k x hx i j).trans (hn x hx j))
    · intro k x hx b c
      rw [hn x hx, hn x hx, k _ ((hr x).mp hx) (b+a) (c+a)]
  · intro b
    simp only [balance, h]
    exact (g.toEquiv.trans (Equiv.addRight (v b))).sum_comp (fun y => sign (r.f (b+a) y))

structure Catalog (U : Type) [AddCommGroup U] [Module F U] [Fintype U] (I : Type) where
  reps : I → Sheets U
  covers : ∀ p : Sheets U, ∃ i, Rel p (reps i)
  distinct : ∀ i j, Same (reps i) (reps j) → i = j

end Sheets
end Gruppen2048.Binary.AffineScalar
