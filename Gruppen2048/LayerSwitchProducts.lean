module

public import Gruppen2048.BitRank

/-! Quadratische Gleichungen als Summen von Produkten linearer Formen.
Der Test berechnet die Diagonale per UND und die Polarisierung
zeilenweise. Die Interpretation braucht nur ein striktes Dreieck. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch.Products

variable {n : ℕ}

abbrev Terms := List (ℕ × ℕ)


def dot (a : ℕ) (x : Vec n) : F := ∑ i, x i * unpack n a i

def mixed (p : ℕ → ℕ) (x : Vec n) : F :=
  ∑ i, ∑ j, if i < j then x i * x j * unpack n (p i.val) j else 0

def chooseWord (i a b : ℕ) := if a.testBit i then b else 0

def pairRow (i a b : ℕ) := chooseWord i a b ^^^ chooseWord i b a

def diag : Terms → ℕ :=
  List.rec 0 fun p _ ih => (p.1 &&& p.2) ^^^ ih

def polar (i : ℕ) : Terms → ℕ :=
  List.rec 0 fun p _ ih => pairRow i p.1 p.2 ^^^ ih

def value (x : Vec n) : Terms → F
  | [] => 0
  | (a,b)::l => dot a x * dot b x + value x l

theorem dot_xor (a b : ℕ) (x : Vec n) : dot (a ^^^ b) x = dot a x + dot b x := by
  simp only [dot,unpack_xor,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem mixed_xor (p q : ℕ → ℕ) (x : Vec n) :
    mixed (fun i => p i ^^^ q i) x = mixed p x + mixed q x := by
  unfold mixed
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h,unpack_xor,mul_add]

theorem unpack_and (a b : ℕ) (i : Fin n) :
    unpack n (a &&& b) i = unpack n a i * unpack n b i := by
  simp only [unpack,Nat.testBit_land]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

theorem unpack_choice (a b : ℕ) (i j : Fin n) :
    unpack n (chooseWord i.val a b) j = unpack n a i * unpack n b j := by
  by_cases h : a.testBit i.val <;> simp [chooseWord,unpack,h]

theorem product (a b : ℕ) (x : Vec n) :
    dot a x * dot b x = dot (a &&& b) x + mixed (fun i => pairRow i a b) x := by
  let t (i j : Fin n) := x i * unpack n a i * (x j * unpack n b j)
  let u (i j : Fin n) := if i < j then t i j else 0
  let v (i j : Fin n) := if i < j then t j i else 0
  have he (i j : Fin n) : t i j =
      (if i = j then x i * unpack n (a &&& b) i else 0) + u i j + v j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [u,v,h,h.ne,h.not_gt]
    · subst j
      rw [unpack_and]
      have casesF : ∀ a : F, a = 0 ∨ a = 1 := by decide +kernel
      rcases casesF (x i) with h|h <;> simp [u,v,t,h]
    · simp [u,v,h,h.ne',h.not_gt]
  have hs : dot a x * dot b x = ∑ i, ∑ j, t i j := by
    rw [dot,dot,Finset.sum_mul]
    simp only [Finset.mul_sum,t]
  rw [hs]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [add_assoc,Finset.sum_comm (f := fun i j => v j i)]
  apply congrArg ((dot (a &&& b) x) + ·)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [u,v,t,pairRow,unpack_xor,Pi.add_apply,unpack_choice]
  split <;> ring

theorem expand (l : Terms) (x : Vec n) :
    value x l = dot (diag l) x + mixed (fun i => polar i l) x := by
  induction l with
  | nil => simp [value,diag,polar,dot,mixed]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    change dot a x * dot b x + value x l =
      dot ((a &&& b) ^^^ diag l) x + mixed (fun i => pairRow i a b ^^^ polar i l) x
    rw [product,ih,dot_xor,mixed_xor]
    abel

structure Check where
  origin : ℕ
  linear : ℕ
  terms : Terms
  reduced : ℕ
  rows : List ℕ

namespace Check

variable (q : Check)

def test (n : ℕ) :=
  ((q.linear ^^^ diag q.terms) == q.reduced) &&
    ((List.range n).map (fun i => polar i q.terms) == q.rows)

def lhs (x : Vec n) := (q.origin : F) + dot q.linear x + value x q.terms
def rhs (x : Vec n) := (q.origin : F) + dot q.reduced x +
  mixed (fun i => q.rows[i]?.getD 0) x

theorem correct (ok : q.test n = true) (x : Vec n) : q.lhs x = q.rhs x := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
  have he (i : Fin n) : q.rows[i.val]?.getD 0 = polar i.val q.terms := by
    rw [← ok.2,List.getElem?_map,List.getElem?_eq_getElem (by simp)]
    simp
  unfold lhs rhs
  rw [← ok.1,dot_xor,expand]
  simp only [mixed,he,add_assoc]

end Check

theorem compare_all (qs : List Check) (ok : qs.all (fun q => q.test n) = true) :
    ∀ q ∈ qs, ∀ x : Vec n, q.lhs x = q.rhs x :=
  fun q h => q.correct (List.all_eq_true.mp ok q h)

#print axioms expand
#print axioms compare_all

end Gruppen2048.Binary.Fourth.Layer.Switch.Products
