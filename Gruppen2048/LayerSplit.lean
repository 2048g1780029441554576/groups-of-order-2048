module

public import Gruppen2048.LayerPolynomial

/-! Jeder Knoten teilt seine tatsächliche Lösungsmenge disjunkt
nach dem ersten Bit. Zahl und Reihenfolge der Restspalten bleiben
beim Übergang zu beiden Kindern erhalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

open Third

theorem head_count {n : ℕ} (p : Vec (n+1) → Prop) :
    Nat.card {x // p x} =
      Nat.card {x : Vec n // p (Fin.cons (0 : F) x)} +
      Nat.card {x : Vec n // p (Fin.cons (1 : F) x)} := by
  let e : (Σ c : F, {x : Vec n // p (Fin.cons c x)}) ≃ {x // p x} :=
    { toFun := fun a => ⟨Fin.cons a.1 a.2.val,a.2.property⟩
      invFun := fun x => ⟨x.val 0, Fin.tail x.val,by simpa using x.property⟩
      left_inv := by
        rintro ⟨c,⟨x,hx⟩⟩
        apply Sigma.ext rfl
        apply heq_of_eq
        apply Subtype.ext
        simp
      right_inv := by intro x; simp }
  have hu : (Finset.univ : Finset F) = {0,1} := by
    ext x
    rcases scalar_cases x with rfl | rfl <;> simp
  rw [← Nat.card_congr e,Nat.card_sigma,hu]
  simp

theorem splitCount_cons (u : List ℕ) (rs : List (List ℕ)) (b c : ℕ) (xs : List ℕ) :
    splitCount (u::rs) b (c::xs) =
      splitCount rs b xs + splitCount rs (b ^^^ c) (addRow u xs) := rfl

theorem one_iff {m n : ℕ} (b c : ℕ) {u xs : List ℕ} (he : u.length = xs.length)
    (rs : List (List ℕ)) (x : Vec n) :
    eval m (c::xs) (u::rs) (Fin.cons (1 : F) x) = unpack m b ↔
      eval m (addRow u xs) rs x = unpack m (b ^^^ c) := by
  rw [eval_one c he,unpack_xor,add_comm (unpack m c),← eq_sub_iff_add_eq,
    sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]

theorem split_eq {m n : ℕ} (rs : List (List ℕ)) (b : ℕ) (xs : List ℕ)
    (hl : xs.length = n) (hb : bounded m (b::xs) = true) (hs : shape m rs n = true) :
    splitCount rs b xs = Nat.card {x : Vec n // eval m xs rs x = unpack m b} := by
  induction rs generalizing n b xs with
  | nil =>
    subst n
    rw [show splitCount [] b xs = leaf b xs from rfl]
    simpa only [eval,quadratic,add_zero] using leaf_eq _ _ _ hb
  | cons u rs ih =>
    cases xs with
    | nil =>
      subst n
      simp [shape] at hs
    | cons c xs =>
      subst n
      simp only [List.length_cons,shape,Bool.and_eq_true,beq_iff_eq] at hs
      simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
      have hb0 : bounded m (b::xs) = true := by
        simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨hb.1,hb.2.2⟩
      have hb1 : bounded m ((b ^^^ c)::addRow u xs) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.xor_lt_two_pow hb.1 hb.2.1),
          addRow_bounded hs.1.2 hb.2.2⟩
      rw [splitCount_cons,ih b xs rfl hb0 hs.2,ih _ _ (addRow_length hs.1.1) hb1 hs.2]
      refine Eq.trans ?_ (head_count (n := xs.length) (fun x => eval m (c::xs) (u::rs) x = unpack m b)).symm
      simp only [eval_zero,one_iff _ _ hs.1.1]

def Holds (c : Code) (x : Vec c.cols.length) :=
  eval c.m c.cols c.rows x = unpack c.m c.b

theorem value_eq {c : Code} (h : valid c = true) :
    value c = 2^c.m * Nat.card {x // Holds c x} / 2^c.r := by
  simp only [valid,Bool.and_eq_true] at h
  change 2^c.m * splitCount c.rows c.b c.cols / 2^c.r = _
  rw [split_eq _ _ _ rfl h.1.1.1 h.1.1.2]
  rfl

#print axioms value_eq

end Gruppen2048.Binary.Fourth.Layer.Eval
