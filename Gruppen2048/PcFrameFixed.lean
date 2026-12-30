module

public import Gruppen2048.PcFrameOrder
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Anzahl der Rahmen, die unter der getwisteten Wirkung fest bleiben. -/
noncomputable def fixedFrames {d : ℕ} (T : Vec d →ₗ[F] Vec d) (j : Fin 6) : ℕ :=
  Nat.card {q : Frame d // twist T j q = q.val}

/-- Anzahl der Fixvektoren von `T`. -/
noncomputable def fixedVectors {d : ℕ} (T : Vec d →ₗ[F] Vec d) : ℕ :=
  Nat.card {x : Vec d // T x = x}

/-- Anzahl der Vektoren im Kern von `T² + T + 1`. -/
noncomputable def rotatingVectors {d : ℕ} (T : Vec d →ₗ[F] Vec d) : ℕ :=
  Nat.card {x : Vec d // T (T x) + T x + x = 0}

/-! ### Allgemeine Zählaussagen -/

/-- Eine endliche Menge zerfällt in ein Prädikat und sein Komplement. -/
theorem card_split {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {a // p a} + Nat.card {a // ¬ p a} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

/-- Entfernen eines Punktes verringert die Anzahl um genau eins. -/
theorem card_remove {α : Type*} [Finite α] (P : α → Prop) (a : α) (ha : P a) :
    Nat.card {x // P x ∧ x ≠ a} + 1 = Nat.card {x // P x} := by
  have h : Nat.card {x : {x // P x} // x.val = a}
      + Nat.card {x : {x // P x} // ¬ x.val = a} = Nat.card {x // P x} :=
    card_split (α := {x // P x}) (fun x => x.val = a)
  have e1 : {x : {x // P x} // x.val = a} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⟨a, ha⟩, rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext x.property.symm)
      right_inv := fun _ => rfl }
  have e2 : {x : {x // P x} // ¬ x.val = a} ≃ {x // P x ∧ x ≠ a} :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : Nat.card Unit = 1 := by
    exact Nat.card_unique
  rw [Nat.card_congr e1, Nat.card_congr e2, hu] at h
  exact (Nat.add_comm _ _).trans h

/-- Geordnete Paare verschiedener Elemente: Quadrat ohne Diagonale. -/
theorem card_distinct_pairs (α : Type*) [Finite α] :
    Nat.card {p : α × α // p.1 ≠ p.2} + Nat.card α = Nat.card α * Nat.card α := by
  have h : Nat.card {p : α × α // p.1 = p.2}
      + Nat.card {p : α × α // ¬ p.1 = p.2} = Nat.card (α × α) :=
    card_split (fun p : α × α => p.1 = p.2)
  have e : {p : α × α // p.1 = p.2} ≃ α :=
    { toFun := fun p => p.val.1
      invFun := fun a => ⟨(a, a), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.property)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod] at h
  exact (Nat.add_comm _ _).trans h

/-- Umrechnung der Paarzahl in Produktform mit abgeschnittener Subtraktion. -/
theorem pairs_arith {o m n : ℕ} (h : o + m = m * m) (hm : m + 1 = n) :
    o = (n - 1) * (n - 2) := by
  subst hm
  cases m with
  | zero => simpa using h
  | succ k =>
    have h1 : k + 1 + 1 - 1 = k + 1 := by omega
    have h2 : k + 1 + 1 - 2 = k := by omega
    have h3 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
    rw [h1, h2]
    rw [h3] at h
    exact Nat.add_right_cancel h

/-! ### Rechnen in Charakteristik zwei -/

theorem vec_add_self {d : ℕ} (x : Vec d) : x + x = 0 := by
  have h : ∀ a : F, a + a = 0 := by
    decide
  funext i
  exact h (x i)

theorem eq_of_add_eq_zero {d : ℕ} {x y : Vec d} (h : x + y = 0) : x = y :=
  calc
    x = x + (y + y) := by rw [vec_add_self y, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-! ### Explizite Form der drei Twists -/

theorem twist_zero {d : ℕ} (T : Vec d →ₗ[F] Vec d) (q : Frame d) :
    twist T 0 q = (T q.val.1, T q.val.2) := by
  rfl

theorem twist_swap {d : ℕ} (T : Vec d →ₗ[F] Vec d) (q : Frame d) :
    twist T 1 q = (T q.val.2, T q.val.1) := by
  rfl

theorem twist_cycle {d : ℕ} (T : Vec d →ₗ[F] Vec d) (q : Frame d) :
    twist T 5 q = (T q.val.1 + T q.val.2, T q.val.1) := by
  rfl

theorem twist_zero_iff {d : ℕ} (T : Vec d →ₗ[F] Vec d) (q : Frame d) :
    twist T 0 q = q.val ↔ T q.val.1 = q.val.1 ∧ T q.val.2 = q.val.2 := by
  rw [twist_zero]
  exact Prod.ext_iff

theorem twist_swap_iff {d : ℕ} (T : Vec d →ₗ[F] Vec d) (q : Frame d) :
    twist T 1 q = q.val ↔ T q.val.2 = q.val.1 ∧ T q.val.1 = q.val.2 := by
  rw [twist_swap]
  exact Prod.ext_iff

theorem twist_cycle_iff {d : ℕ} (T : Vec d →ₗ[F] Vec d) (q : Frame d) :
    twist T 5 q = q.val ↔
      T q.val.1 + T q.val.2 = q.val.1 ∧ T q.val.1 = q.val.2 := by
  rw [twist_cycle]
  exact Prod.ext_iff

/-! ### Der triviale Fall -/

/-- Feste Rahmen sind Paare verschiedener, von null verschiedener Fixvektoren. -/
noncomputable def zeroEquiv {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    {q : Frame d // twist T 0 q = q.val} ≃
      {p : {x : Vec d // T x = x ∧ x ≠ 0} × {x : Vec d // T x = x ∧ x ≠ 0} //
        p.1 ≠ p.2} where
  toFun q :=
    ⟨(⟨q.val.val.1, ((twist_zero_iff T q.val).1 q.property).1, q.val.property.1⟩,
      ⟨q.val.val.2, ((twist_zero_iff T q.val).1 q.property).2, q.val.property.2.1⟩), by
      intro h
      have h' := congrArg Subtype.val h
      exact q.val.property.2.2 h'⟩
  invFun p :=
    ⟨⟨(p.val.1.val, p.val.2.val), p.val.1.property.2, p.val.2.property.2,
        fun h => p.property (Subtype.ext h)⟩,
      (twist_zero_iff T _).2 ⟨p.val.1.property.1, p.val.2.property.1⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem fixedFrames_zero {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    fixedFrames T 0 = (fixedVectors T - 1) * (fixedVectors T - 2) := by
  -- Zuerst wird der Nullvektor entfernt, danach die Diagonale.
  have hm : Nat.card {x : Vec d // T x = x ∧ x ≠ 0} + 1 = fixedVectors T :=
    card_remove (fun x : Vec d => T x = x) 0 (map_zero T)
  have ho := card_distinct_pairs {x : Vec d // T x = x ∧ x ≠ 0}
  have he : fixedFrames T 0 =
      Nat.card {p : {x : Vec d // T x = x ∧ x ≠ 0} × {x : Vec d // T x = x ∧ x ≠ 0} //
        p.1 ≠ p.2} := Nat.card_congr (zeroEquiv T)
  rw [he]
  exact pairs_arith ho hm

/-! ### Die Vertauschung -/

/-- Ein nicht fester Vektor mit `T² x = x` liefert einen Rahmen `(x, T x)`. -/
theorem swap_mem {d : ℕ} (T : Vec d →ₗ[F] Vec d) {x : Vec d}
    (h : T (T x) = x) (hne : ¬ T x = x) : x ≠ 0 ∧ T x ≠ 0 ∧ x ≠ T x := by
  refine ⟨?_, ?_, fun h' => hne h'.symm⟩
  · intro hx
    apply hne
    rw [hx, map_zero]
  · intro hx
    have h1 : T (T x) = 0 := by rw [hx, map_zero]
    have h0 : x = 0 := h.symm.trans h1
    exact hne (hx.trans h0.symm)

/-- Aus den Vertauschungsgleichungen folgt `T² x = x`. -/
theorem swap_rel {d : ℕ} (T : Vec d →ₗ[F] Vec d) {x y : Vec d}
    (h1 : T y = x) (h2 : T x = y) : T (T x) = x := by
  rw [h2, h1]

/-- Unter der Vertauschung feste Rahmen haben die Gestalt `(x, T x)`. -/
noncomputable def swapEquiv {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    {q : Frame d // twist T 1 q = q.val} ≃
      {x : {x : Vec d // (T.comp T) x = x} // ¬ T x.val = x.val} where
  toFun q :=
    ⟨⟨q.val.val.1, swap_rel T ((twist_swap_iff T q.val).1 q.property).1
        ((twist_swap_iff T q.val).1 q.property).2⟩, by
      intro hx
      have h2 := ((twist_swap_iff T q.val).1 q.property).2
      exact q.val.property.2.2 (hx.symm.trans h2)⟩
  invFun x :=
    ⟨⟨(x.val.val, T x.val.val), swap_mem T x.val.property x.property⟩,
      (twist_swap_iff T _).2 ⟨x.val.property, rfl⟩⟩
  left_inv := fun q =>
    Subtype.ext (Subtype.ext
      (Prod.ext rfl ((twist_swap_iff T q.val).1 q.property).2))
  right_inv := fun _ => rfl

/-- Fixvektoren von `T` sind genau die `T`-festen unter den Fixvektoren von `T²`. -/
noncomputable def fixedInSquareEquiv {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    {x : {x : Vec d // (T.comp T) x = x} // T x.val = x.val} ≃
      {x : Vec d // T x = x} where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, swap_rel T x.property x.property⟩, x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem fixedFrames_swap {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    fixedFrames T 1 + fixedVectors T = fixedVectors (T.comp T) := by
  have h : Nat.card {x : {x : Vec d // (T.comp T) x = x} // T x.val = x.val}
      + Nat.card {x : {x : Vec d // (T.comp T) x = x} // ¬ T x.val = x.val}
        = fixedVectors (T.comp T) :=
    card_split (α := {x : Vec d // (T.comp T) x = x}) (fun x => T x.val = x.val)
  have h1 : Nat.card {x : {x : Vec d // (T.comp T) x = x} // T x.val = x.val}
      = fixedVectors T := Nat.card_congr (fixedInSquareEquiv T)
  have h2 : fixedFrames T 1 =
      Nat.card {x : {x : Vec d // (T.comp T) x = x} // ¬ T x.val = x.val} :=
    Nat.card_congr (swapEquiv T)
  rw [h2, ← h1]
  exact (Nat.add_comm _ _).trans h

/-! ### Der Dreierzyklus -/

/-- Die Gleichungen des Dreierzyklus ergeben `T² x + T x + x = 0`. -/
theorem cycle_rel {d : ℕ} (T : Vec d →ₗ[F] Vec d) {x y : Vec d}
    (h1 : T x + T y = x) (h2 : T x = y) : T (T x) + T x + x = 0 := by
  subst h2
  rw [add_comm (T (T x)) (T x), h1]
  exact vec_add_self x

/-- Umkehrung: die Kerngleichung liefert die erste Zyklusgleichung. -/
theorem cycle_back {d : ℕ} (T : Vec d →ₗ[F] Vec d) {x : Vec d}
    (h : T (T x) + T x + x = 0) : T x + T (T x) = x :=
  (add_comm (T x) (T (T x))).trans (eq_of_add_eq_zero h)

/-- Ein Kernvektor ungleich null liefert einen Rahmen `(x, T x)`. -/
theorem cycle_mem {d : ℕ} (T : Vec d →ₗ[F] Vec d) {x : Vec d}
    (h : T (T x) + T x + x = 0) (hx : x ≠ 0) : x ≠ 0 ∧ T x ≠ 0 ∧ x ≠ T x := by
  refine ⟨hx, fun h0 => hx ?_, fun h1 => hx ?_⟩
  · simpa [h0] using h
  · have h2 : T x = x := h1.symm
    have h3 : T (T x) = x := swap_rel T h2 h2
    rw [h3, h2, vec_add_self x, zero_add] at h
    exact h

/-- Unter dem Dreierzyklus feste Rahmen entsprechen Kernvektoren ungleich null. -/
noncomputable def cycleEquiv {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    {q : Frame d // twist T 5 q = q.val} ≃
      {x : Vec d // T (T x) + T x + x = 0 ∧ x ≠ 0} where
  toFun q :=
    ⟨q.val.val.1, cycle_rel T ((twist_cycle_iff T q.val).1 q.property).1
      ((twist_cycle_iff T q.val).1 q.property).2, q.val.property.1⟩
  invFun x :=
    ⟨⟨(x.val, T x.val), cycle_mem T x.property.1 x.property.2⟩,
      (twist_cycle_iff T _).2 ⟨cycle_back T x.property.1, rfl⟩⟩
  left_inv := fun q =>
    Subtype.ext (Subtype.ext
      (Prod.ext rfl ((twist_cycle_iff T q.val).1 q.property).2))
  right_inv := fun _ => rfl

theorem fixedFrames_cycle {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    fixedFrames T 5 + 1 = rotatingVectors T := by
  have h0 : T (T 0) + T 0 + 0 = 0 := by simp
  have hm : Nat.card {x : Vec d // T (T x) + T x + x = 0 ∧ x ≠ 0} + 1
      = rotatingVectors T :=
    card_remove (fun x : Vec d => T (T x) + T x + x = 0) 0 h0
  have he : fixedFrames T 5 =
      Nat.card {x : Vec d // T (T x) + T x + x = 0 ∧ x ≠ 0} :=
    Nat.card_congr (cycleEquiv T)
  rw [he]
  exact hm

end Gruppen2048.PC.Plane
