module

public import Gruppen2048.QuarticFlatPreimage

/-! Finite sums and changes of index for weighted incidences. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {A B : Type} [Finite A] [Finite B]

noncomputable def tally (w : A → ℕ) : ℕ :=
  let := Fintype.ofFinite A
  ∑ a, w a

theorem tally_congr {f g : A → ℕ} (h : ∀ a, f a = g a) : tally f = tally g :=
  congrArg tally (funext h)

theorem tally_equiv (e : A ≃ B) (f : A → ℕ) (g : B → ℕ) (h : ∀ a, f a = g (e a)) :
    tally f = tally g := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  exact Fintype.sum_equiv e f g h

theorem tally_const (A : Type) [Finite A] (c : ℕ) : tally (fun _ : A => c) = Nat.card A * c := by
  let := Fintype.ofFinite A
  simp only [tally,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem tally_add (f g : A → ℕ) :
    tally (fun a => f a + g a) = tally f + tally g := by
  unfold tally
  exact Finset.sum_add_distrib

theorem tally_mul (f : A → ℕ) (c : ℕ) :
    tally (fun a => f a * c) = tally f * c := by
  unfold tally
  exact (Finset.sum_mul ..).symm

theorem mul_tally (c : ℕ) (f : A → ℕ) :
    tally (fun a => c * f a) = c * tally f := by
  unfold tally
  exact (Finset.mul_sum ..).symm

theorem tally_sigma {T : A → Type} [∀ a, Finite (T a)] (f : (Σ a, T a) → ℕ) :
    tally f = tally (fun a => tally (fun t => f ⟨a,t⟩)) := by
  let := Fintype.ofFinite A
  let (a : A) := Fintype.ofFinite (T a)
  unfold tally
  rw [Subsingleton.elim (Fintype.ofFinite (Σ a, T a))
    (inferInstance : Fintype (Σ a, T a))]
  exact Fintype.sum_sigma f

theorem tally_fiber (p : A → B) (f : A → ℕ) :
    tally f = tally (fun b => tally (fun x : {a // p a = b} => f x.val)) := by
  rw [← tally_sigma (T := fun b => {a // p a = b}) (fun x => f x.2.val)]
  exact tally_equiv (Equiv.sigmaFiberEquiv p).symm _ _ fun _ => rfl

theorem tally_split (p : A → Prop) (f : A → ℕ) :
    tally f = tally (fun a : {x // p x} => f a.val) +
      tally (fun a : {x // ¬p x} => f a.val) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite {x // p x}
  let := Fintype.ofFinite {x // ¬p x}
  let e := Equiv.sumCompl p
  rw [tally_equiv e.symm f (fun u => f (e u)) (fun a => congrArg f (e.apply_symm_apply a).symm)]
  unfold tally
  rw [Subsingleton.elim (Fintype.ofFinite ({x // p x} ⊕ {x // ¬p x}))
    (inferInstance : Fintype ({x // p x} ⊕ {x // ¬p x})),Fintype.sum_sum_type]
  rfl

theorem card_split (p : A → Prop) :
    Nat.card A = Nat.card {x // p x} + Nat.card {x // ¬p x} := by
  simpa only [tally_const,mul_one] using tally_split p (fun _ => 1)

theorem card_partition {p q : A → Prop} (h : ∀ a, p a ↔ ¬ q a) :
    Nat.card A = Nat.card {x // q x} + Nat.card {x // p x} := by
  rw [show p = fun x => ¬q x from funext fun a => propext (h a)]
  exact card_split q

omit [Finite A] in
theorem card_only (p : A → Prop) (x : A) (h : ∀ a, p a ↔ a = x) :
    Nat.card {a // p a} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (((h _).mp a.property).trans ((h _).mp b.property).symm)⟩,
    ⟨⟨x,(h x).mpr rfl⟩⟩⟩

end Gruppen2048.Binary.Fourth.Flat.Incidence
