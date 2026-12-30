module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

/-! # Bahnensummen aus Wäldern von Bewegungen -/

@[expose] public section

namespace Gruppen2048.Chain.Forest

/-- Ein Baum: Bewegung m, Kinder, Geschwister. -/
inductive Tr where
  | nil
  | node (m : ℕ) (child next : Tr)

variable (mv : ℕ → ℕ → ℕ)

def size : Tr → ℕ
  | .nil => 0
  | .node _ c n => size c + size n + 1

def visit : Tr → ℕ → List ℕ
  | .nil, _ => []
  | .node m c n, x => mv m x :: (visit c (mv m x) ++ visit n x)

def mask : Tr → ℕ → ℕ
  | .nil, _ => 0
  | .node m c n, x => 2^(mv m x) ||| (mask c (mv m x) ||| mask n x)

def listMask (l : List ℕ) : ℕ := l.foldr (fun x a => 2^x ||| a) 0

/-- Die Bewegungen m < M werden benutzt. -/
def below (M : ℕ) : Tr → Bool
  | .nil => true
  | .node m c n => decide (m < M) && (below M c && below M n)

theorem visit_length : ∀ (t : Tr) (x : ℕ), (visit mv t x).length = size t
  | .nil, _ => rfl
  | .node m c n, x => by
    change (visit mv c (mv m x) ++ visit mv n x).length + 1 = size c + size n + 1
    rw [List.length_append,visit_length c,visit_length n]

theorem listMask_append (a b : List ℕ) : listMask (a ++ b) = listMask a ||| listMask b := by
  induction a with
  | nil => exact (Nat.zero_or _).symm
  | cons x a ih =>
    change 2^x ||| listMask (a++b) = (2^x ||| listMask a) ||| listMask b
    rw [ih,Nat.or_assoc]

theorem visit_mask : ∀ (t : Tr) (x : ℕ), mask mv t x = listMask (visit mv t x)
  | .nil, _ => rfl
  | .node m c n, x => by
    change 2^(mv m x) ||| (mask mv c (mv m x) ||| mask mv n x) = 2^(mv m x) ||| listMask (visit mv c (mv m x) ++ visit mv n x)
    rw [listMask_append,visit_mask c,visit_mask n]

theorem listMask_mem (l : List ℕ) (i : ℕ) : (listMask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [listMask]
  | cons x l ih =>
    change (2^x ||| listMask l).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_iff,List.mem_cons]
    exact or_congr_left eq_comm

theorem visit_good {M : ℕ} {S : ℕ → Prop} {f : ℕ → ℤ} (h : ∀ m < M, ∀ x, S x → S (mv m x) ∧ f (mv m x) = f x) :
    ∀ (t : Tr) (x : ℕ), below M t = true → S x → ∀ y ∈ visit mv t x, S y ∧ f y = f x
  | .nil, _, _, _, _, hy => absurd hy List.not_mem_nil
  | .node m c n, x, hb, hx, y, hy => by
    rw [below,Bool.and_eq_true,Bool.and_eq_true] at hb
    have h1 := h m (of_decide_eq_true hb.1) x hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1
    rcases List.mem_append.mp hy with hy | hy
    · have h2 := visit_good h c _ hb.2.1 h1.1 y hy
      exact ⟨h2.1,h2.2.trans h1.2⟩
    · exact visit_good h n x hb.2.2 hx y hy

/-- Alle Zustände eines Waldes mit Wurzeln. -/
def states (rs : List (ℕ × Tr)) : List ℕ := rs.flatMap fun r => r.1 :: visit mv r.2 r.1

def check (M : ℕ) (rs : List (ℕ × Tr)) (Z : List ℕ) : Bool :=
  (rs.all fun r => below M r.2) && ((rs.map fun r => size r.2 + 1).sum == Z.length &&
    (rs.foldr (fun r a => (2^r.1 ||| mask mv r.2 r.1) ||| a) 0 == listMask Z))

theorem forest_sum {M : ℕ} {rs : List (ℕ × Tr)} {Z : List ℕ} (hn : Z.Nodup) (hc : check mv M rs Z = true) {f : ℕ → ℤ}
    (h : ∀ m < M, ∀ x ∈ Z, mv m x ∈ Z ∧ f (mv m x) = f x) :
    (Z.map f).sum = (rs.map fun r => ((size r.2 + 1 : ℕ) : ℤ) * f r.1).sum := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hc
  obtain ⟨h1,h2,h3⟩ := hc
  have hl : ∀ rs : List (ℕ × Tr), (states mv rs).length = (rs.map fun r => size r.2 + 1).sum := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [states,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      change (visit mv r.2 r.1).length + 1 + (states mv rs).length = _
      rw [visit_length,ih]
  have hm : ∀ rs : List (ℕ × Tr), rs.foldr (fun r a => (2^r.1 ||| mask mv r.2 r.1) ||| a) 0 = listMask (states mv rs) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldr_cons,ih,visit_mask]
      change _ = listMask ((r.1 :: visit mv r.2 r.1) ++ states mv rs)
      rw [listMask_append]; rfl
  have hs : Z ⊆ states mv rs := by
    intro z hz
    rw [← listMask_mem,← hm,h3,listMask_mem]; exact hz
  have hp : Z.Perm (states mv rs) := (hn.subperm hs).perm_of_length_le (by rw [hl,h2])
  rw [(hp.map f).sum_eq]
  have hroot : ∀ r ∈ rs, r.1 ∈ Z := by
    intro r hr
    exact hp.mem_iff.mpr (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩)
  have hg : ∀ qs : List (ℕ × Tr), (∀ r ∈ qs, r.1 ∈ Z ∧ below M r.2 = true) →
      ((states mv qs).map f).sum = (qs.map fun r => ((size r.2 + 1 : ℕ) : ℤ) * f r.1).sum := by
    intro qs
    induction qs with
    | nil => intro _; rfl
    | cons r qs ih =>
      intro hq
      have h4 := hq r List.mem_cons_self
      have h5 := visit_good mv (S := (· ∈ Z)) h r.2 r.1 h4.2 h4.1
      have h6 : ((r.1 :: visit mv r.2 r.1).map f).sum = ((size r.2 + 1 : ℕ) : ℤ) * f r.1 := by
        rw [List.map_cons,List.sum_cons,List.map_congr_left (g := fun _ => f r.1) (fun y hy => (h5 y hy).2),List.map_const',
          List.sum_replicate,visit_length,nsmul_eq_mul]
        push_cast; ring
      change (((r.1 :: visit mv r.2 r.1) ++ states mv qs).map f).sum = _
      rw [List.map_append,List.sum_append,h6,ih (fun q hq' => hq q (List.mem_cons_of_mem _ hq')),List.map_cons,List.sum_cons]
  exact hg rs fun r hr => ⟨hroot r hr,List.all_eq_true.mp h1 r hr⟩

end Gruppen2048.Chain.Forest
