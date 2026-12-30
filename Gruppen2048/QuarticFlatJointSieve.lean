module

public import Gruppen2048.QuarticFlatJointFourier

/-! Weighted inclusion and exclusion over the two nested kernels of a row map. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {k : ℕ} {A : Type} [Finite A]

noncomputable def indicator (h : Prop) (n : ℕ) : ℕ := by
  classical
  exact if h then n else 0

theorem yes {h : Prop} (hp : h) (n : ℕ) : indicator h n = n := by simp [indicator,hp]

theorem no {h : Prop} (hp : ¬h) (n : ℕ) : indicator h n = 0 := by simp [indicator,hp]

theorem tally_indicator (P : A → Prop) (f : A → ℕ) :
    tally (fun x => indicator (P x) (f x)) = tally (fun x : {x // P x} => f x.val) := by
  rw [tally_split P]
  have he : tally (fun x : {x // ¬P x} => indicator (P x.val) (f x.val)) = 0 := by
    refine (tally_congr (g := fun _ => 0) (fun x => no x.property _)).trans ?_
    rw [tally_const,mul_zero]
  rw [he,add_zero]
  exact tally_congr fun x => yes x.property _

theorem tally_list {B : Type} (xs : List B) (f : B → A → ℕ) :
    tally (fun a => (xs.map (fun x => f x a)).sum) =
      (xs.map (fun x => tally (f x))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,tally_const,mul_zero]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,tally_add,ih]

structure Term (k : ℕ) where
  rows : List (Vec k)
  x : Vec k
  coeff : ℕ

abbrev Kernel (k : ℕ) := Submodule F (Vec k)

def Accept (P T : Kernel k) (t : Term k) := (∀ z ∈ t.rows, z ∈ P) ∧ t.x ∈ T

noncomputable def hits (P T : Kernel k) (xs : List (Term k)) :=
  (xs.map fun t => indicator (Accept P T t) t.coeff).sum

def Sieve (K : BasisChange k) (pos neg : List (Term k)) :=
  ∀ P T : Kernel k, P ≤ T → (∀ z ∈ P, Code.dual K z ∈ P) →
    hits P T pos = indicator (P = ⊥) (Nat.card T) + hits P T neg

noncomputable def countTerms (P T : A → Kernel k) (n : ℕ) (xs : List (Term k)) :=
  (xs.map fun t => t.coeff * (Nat.card {a // Accept (P a) (T a) t} * n)).sum

theorem term_sum (P T : A → Kernel k) (n : ℕ) (xs : List (Term k)) :
    countTerms P T n xs = tally (fun a => hits (P a) (T a) xs * n) := by
  have hm (xs : List ℕ) : xs.sum * n = (xs.map (· * n)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.sum_cons,add_mul,List.map_cons,ih]
  unfold hits
  simp only [hm,List.map_map,Function.comp_def]
  rw [tally_list xs (fun t a => indicator (Accept (P a) (T a) t) t.coeff * n)]
  unfold countTerms
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have hh (a) : indicator (Accept (P a) (T a) t) t.coeff * n =
      indicator (Accept (P a) (T a) t) (t.coeff * n) := by
    classical
    simp [indicator,ite_mul]
  rw [tally_congr hh,tally_indicator,tally_const]
  ring

theorem sieve_count {K : BasisChange k} {pos neg : List (Term k)} (s : Sieve K pos neg)
    (P T : A → Kernel k) (n : ℕ) (hp : ∀ a, P a ≤ T a)
    (hs : ∀ a z, z ∈ P a → Code.dual K z ∈ P a) :
    countTerms P T n pos = tally (fun a : {x // P x = ⊥} => Nat.card (T a.val) * n) +
      countTerms P T n neg := by
  rw [term_sum,term_sum]
  have he (a) : hits (P a) (T a) pos * n =
      indicator (P a = ⊥) (Nat.card (T a) * n) + hits (P a) (T a) neg * n := by
    classical
    rw [s _ _ (hp a) (hs a),add_mul]
    simp [indicator,ite_mul]
  rw [tally_congr he,tally_add,tally_indicator]

end Gruppen2048.Binary.Fourth.Flat.Joint
