module

public import Gruppen2048.CubicWideLift

/-! Small checks of the affine lift on the active coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Diagonal

open Pairing

variable {d r : ℕ}

def code (x : Vec d) := pack (fun z : F => decide (z = 1)) (List.ofFn x)

theorem read_code (x : Vec d) : unpack d (code x) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simp
  rw [code,unpack,pack_bit _ hi,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp only [Option.getD_some,List.getElem_ofFn,Fin.eta,decide_eq_true_eq]
  rcases scalar_cases (x i) with h | h <;> simp [h]

theorem code_bound (x : Vec d) : code x < 2^d := by
  simpa only [code,List.length_ofFn] using pack_bound (fun z : F => decide (z = 1)) (List.ofFn x)

def eval (cs : List ℕ) (x : Vec d) := unpack d (applyBits cs (code x))

theorem eval_eq {a : First d} {cs : List ℕ} (h : Encodes a cs) :
    (eval cs : Vec d → Vec d) = a := by
  funext x
  rw [eval,h.apply,read_code]

def get (w : ℕ) (x : Vec r) := unpack 2 (w >>> (2 * code x))

abbrev allV (n : ℕ) (p : Vec n → Prop) := ∀ i : Fin (2^n), p (unpack n i.val)

theorem allV_iff (p : Vec d → Prop) : allV d p ↔ ∀ v, p v :=
  ((unpack_bijective d).surjective.forall).symm

abbrev same (x y : Vec 2) := ∀ i, x i = y i

theorem same_iff (x y : Vec 2) : same x y ↔ x = y := ⟨funext,congrFun⟩

abbrev Test (p : Factors r) (as qs : List ℕ) (l u : ℕ) : Prop :=
  (allV r fun x => same (eval qs (p.form x x)) (p.form (eval as x) (eval as x))) ∧
  (allV r fun x => allV 2 fun y =>
    same (eval qs (mult (p.sign x) y)) (mult (p.sign (eval as x)) (eval qs y))) ∧
  same (get l (0 : Vec r)) 0 ∧ same (get u (0 : Vec 2)) 0 ∧
  (allV 2 fun x => allV 2 fun y =>
    same (eval qs (carrierTwist Id₂ x y) + get u (x+y))
      (get u x + get u y + carrierTwist Id₂ (eval qs x) (eval qs y))) ∧
  (allV r fun x => allV r fun y =>
    same (eval qs (p.form x y) + get l (x+y)) (get l x + get l y + p.form (eval as x) (eval as y))) ∧
  (allV r fun x => same (get u (p.form x x)) (get l x + mult (p.sign (eval as x)) (get l x)))

theorem lift_of_test {a : First r} {Q : First 2} {as qs : List ℕ} {l u : ℕ} {p : Factors r}
    (ha : Encodes a as) (hq : Encodes Q qs) (ht : Test p as qs l u) :
    Lift p a Q (get l) (get u) := by
  simp only [Test,allV_iff,same_iff,eval_eq ha,eval_eq hq] at ht
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ht
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

#print axioms lift_of_test

end Gruppen2048.Binary.Third.Wide.Diagonal
