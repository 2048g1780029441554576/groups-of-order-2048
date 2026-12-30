module

public import Gruppen2048.LayerRootRowFold

/-! Completeness of the sparse comparison allows alternative evaluation orders
while keeping the original dispatch theorem. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Fast

def Ordered : ℕ → Program → Prop
  | _, [] => True
  | l, (a,v)::p => l ≤ a ∧ v ≠ 0 ∧ Ordered (a+1) p

theorem Ordered.lower {l m : ℕ} {p : Program} (h : Ordered m p) (hle : l ≤ m) :
    Ordered l p := by
  cases p with
  | nil => trivial
  | cons z p =>
    rcases z with ⟨a,v⟩
    exact ⟨hle.trans h.1,h.2⟩

theorem Ordered.push_ok {l a v : ℕ} {p : Program} (h : Ordered (a+1) p) (hle : l ≤ a) :
    Ordered l (push a v p) := by
  unfold push
  split
  · exact h.lower (by omega)
  · next hv => exact ⟨hle,hv,h⟩

theorem Ordered.insert_ok {l a v : ℕ} {p : Program} (h : Ordered l p) (hle : l ≤ a) :
    Ordered l (ins a v p) := by
  induction p generalizing l with
  | nil => exact Ordered.push_ok (by trivial) hle
  | cons z p ih =>
    rcases z with ⟨b,w⟩
    rw [ins]
    split
    · next he =>
      subst b
      exact Ordered.push_ok h.2.2 hle
    · next hn =>
      split
      · next hlt => exact Ordered.push_ok ⟨hlt,h.2⟩ hle
      · next hge => exact ⟨h.1,h.2.1,ih h.2.2 (by omega)⟩

theorem Ordered.below {l x : ℕ} {p : Program} (h : Ordered l p) (hx : x < l) :
    applyProg x p = 0 := by
  induction p generalizing l with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,v⟩
    have hu := hx.trans_le h.1
    have hn : x &&& a ≠ a := ne_of_lt (Nat.and_le_left.trans_lt hu)
    rw [applyProg,if_neg hn,ih h.2.2 (by omega),Nat.xor_zero]

theorem same_complete {p q : Program} (h : ∀ x, applyProg x p = applyProg x q) :
    same p q = true := by
  have ho (u : Program) : Ordered 0 (norm u) := by
    induction u with
    | nil => trivial
    | cons z u ih => exact ih.insert_ok (Nat.zero_le _)
  have hz (x : ℕ) : applyProg x (norm (p++q)) = 0 := by
    rw [eval_norm,eval_append,h,Nat.xor_self]
  have ht := ho (p++q)
  unfold same
  generalize norm (p++q) = u at *
  cases u with
  | nil => rfl
  | cons z u =>
    rcases z with ⟨a,v⟩
    have he := hz a
    rw [applyProg,if_pos (Nat.and_self a),ht.2.2.below (Nat.lt_succ_self _),Nat.xor_zero] at he
    exact (ht.2.1 he).elim

theorem same2_complete {p q : PairCode} (h : ∀ x, read x p = read x q) : same2 p q = true :=
  Bool.and_eq_true_iff.mpr ⟨same_complete (fun i => congrArg Prod.fst (h i)),
    same_complete (fun i => congrArg Prod.snd (h i))⟩

#print axioms same2_complete
end Gruppen2048.Binary.Fourth.Layer.Symbol
