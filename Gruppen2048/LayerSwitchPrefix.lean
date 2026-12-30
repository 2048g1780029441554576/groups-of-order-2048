module

public import Gruppen2048.LayerSplit

/-! Eine freie Ergänzungszeile zur aktiven Marke ist zulässig, wenn
ihr Koordinatenvektor im Quotienten ungleich null ist. Ihre Variablen
stehen im Präfix. Das Nullpräfix braucht nur das Ende desselben Codes. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Eval

def initial : ℕ → {n : ℕ} → Vec n → Prop
  | 0, _, _ => True
  | _+1, 0, _ => False
  | k+1, _+1, x => x 0 = 0 ∧ initial k (Fin.tail x)

variable {m n : ℕ}

theorem cons_zero (c : ℕ) (xs : List ℕ) (rs : List (List ℕ)) (x : Vec n) :
    eval m (c::xs) rs (Fin.cons (0 : F) x) = eval m xs rs.tail x := by
  cases rs with
  | nil => simp [eval,matrix_cons,quadratic]
  | cons r rs => exact eval_zero _ _ _ _ _

theorem remove_head (k b c : ℕ) (xs : List ℕ) (rs : List (List ℕ)) :
    Nat.card {x : Vec (n+1) // eval m (c::xs) rs x = unpack m b ∧ initial (k+1) x} =
      Nat.card {x : Vec n // eval m xs rs.tail x = unpack m b ∧ initial k x} := by
  have he (x : Vec (n+1)) (h : x 0 = 0) : Fin.cons (0 : F) (Fin.tail x) = x := by
    conv => lhs; arg 1; rw [← h]
    simp
  apply Nat.card_congr
  refine ⟨fun x => ⟨Fin.tail x.val,?_,x.property.2.2⟩,
          fun x => ⟨Fin.cons (0 : F) x.val,?_,?_⟩,?_,?_⟩
  · rw [← cons_zero c xs rs,he x.val x.property.2.1]
    exact x.property.1
  · rw [cons_zero]
    exact x.property.1
  · simp [initial,x.property.2]
  · intro x
    exact Subtype.ext (he x.val x.property.2.1)
  · intro x
    apply Subtype.ext
    simp

theorem count_initial (k b : ℕ) (xs : List ℕ) (rs : List (List ℕ))
    (hk : k ≤ n) (hl : xs.length = n)
    (hb : bounded m (b::xs) = true) (hs : shape m rs n = true) :
    Nat.card {x : Vec n // eval m xs rs x = unpack m b ∧ initial k x} =
      splitCount (rs.drop k) b (xs.drop k) := by
  induction k generalizing n xs rs with
  | zero =>
    simp only [initial,and_true,List.drop_zero]
    exact (split_eq _ _ _ hl hb hs).symm
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases xs with
      | nil => simp at hl
      | cons c xs =>
        rw [remove_head]
        have hb' : bounded m (b::xs) = true := by
          simp only [bounded,List.all_cons,Bool.and_eq_true] at hb ⊢
          exact ⟨hb.1,hb.2.2⟩
        have hs' : shape m rs.tail n = true := by
          cases rs with
          | nil => rfl
          | cons r rs => exact (Bool.and_eq_true_iff.mp hs).2
        rw [ih xs rs.tail (by omega) (by simpa using hl) hb' hs']
        cases rs <;> simp

structure System where
  width : ℕ
  scale : ℕ
  extra : Option ℕ
  b : ℕ
  cols : List ℕ
  rows : List (List ℕ)

namespace System
variable (s : System)

def eqn (x : Vec s.cols.length) :=
  eval s.width s.cols s.rows x = unpack s.width s.b

def excluded (x : Vec s.cols.length) :=
  match s.extra with
  | none => False
  | some k => initial k x

noncomputable def solutions : ℕ :=
  2 ^ s.scale * Nat.card {x : Vec s.cols.length // s.eqn x ∧ ¬ s.excluded x}

def valid : Bool :=
  bounded s.width (s.b::s.cols) && shape s.width s.rows s.cols.length &&
    decide (s.extra.getD 0 ≤ s.cols.length)

def bad : ℕ :=
  match s.extra with
  | none => 0
  | some k => splitCount (s.rows.drop k) s.b (s.cols.drop k)

def compute : ℕ := 2 ^ s.scale * (splitCount s.rows s.b s.cols - s.bad)

theorem split_card {α : Type} [Finite α] (p q : α → Prop) :
    Nat.card {x // p x ∧ ¬ q x} = Nat.card {x // p x} - Nat.card {x // p x ∧ q x} := by
  classical
  let _ := Fintype.ofFinite α
  let e (r : α → Prop) : {x // p x ∧ r x} ≃ {x : {x // p x} // r x.val} :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      invFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e (fun x => ¬ q x)),Nat.card_congr (e q)]
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl (fun x : {x // p x} => q x.val)

theorem correct (hs : s.valid = true) : s.solutions = s.compute := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hs
  have hh : Nat.card {x // s.eqn x ∧ s.excluded x} = s.bad := by
    unfold excluded bad
    cases h : s.extra with
    | none => simp
    | some k =>
      exact count_initial k s.b s.cols s.rows (by simpa [h] using hs.2) rfl hs.1.1 hs.1.2
  rw [solutions,split_card,hh,compute,split_eq _ _ _ rfl hs.1.1 hs.1.2]
  rfl
end System

#print axioms count_initial
#print axioms System.correct
end Gruppen2048.Binary.Fourth.Layer.Switch
