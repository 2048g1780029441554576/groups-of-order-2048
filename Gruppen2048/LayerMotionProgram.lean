module

public import Gruppen2048.LayerMotionDeck
public import Gruppen2048.CubicFoldCat

/-! Ein Monomtest per UND mit der Variablenmaske ersetzt die Auswertung der einzelnen Variablen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support ANF Third.Pairing.Fold

abbrev Program := List (ℕ × ℕ)

def applyProg (x : ℕ) : Program → ℕ
  | [] => 0
  | (a,b)::l => (if x &&& a = a then b else 0) ^^^ applyProg x l

def mask {α : Type} (f : α → ℕ) (u : List α) := u.foldr (fun i a => 2^(f i) ||| a) 0

def compile {α : Type} (f : α → ℕ) (v : Forms α k) : Program :=
  (List.ofFn fun i : Fin k => (v i).map (fun m => (mask f m,2^i.val))).flatten

theorem land_or (x a b : ℕ) : x &&& (a ||| b) = a ||| b ↔ x &&& a = a ∧ x &&& b = b := by
  have he (p q : ℕ) : p = q ↔ ∀ i, p.testBit i = q.testBit i := ⟨by rintro rfl i; rfl,Nat.eq_of_testBit_eq⟩
  simp only [he,Nat.testBit_land,Nat.testBit_or]
  rw [← forall_and]
  apply forall_congr'
  intro i
  cases x.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> decide

theorem land_pow (x n : ℕ) : x &&& 2^n = 2^n ↔ x.testBit n = true := by
  constructor
  · intro h
    have hh := congrArg (fun z : ℕ => z.testBit n) h
    simpa [Nat.testBit_land] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hn : n = i
    · subst i; simp [Nat.testBit_land,h]
    · simp [Nat.testBit_land,Nat.testBit_two_pow,hn]

variable {α : Type}

theorem mask_eq (x : ℕ) (f : α → ℕ) (m : List α) :
    (if x &&& mask f m = mask f m then (1 : F) else 0) =
      m.foldr (fun i a => (if x.testBit (f i) then (1:F) else 0)*a) 1 := by
  induction m with
  | nil => simp [mask]
  | cons i l ih =>
    rw [List.foldr_cons,← ih,show mask f (i::l) = 2^(f i) ||| mask f l from rfl]
    simp only [land_or,land_pow]
    cases hx : x.testBit (f i) <;> simp

theorem calc_row (x : ℕ) (f : α → ℕ) (v : Expr α) (j : Fin k) :
    unpack k (applyProg x (v.map fun m => (mask f m,2^j.val))) =
      run (fun i => if x.testBit (f i) then 1 else 0) v • unit j := by
  induction v with
  | nil => simp [applyProg,run]
  | cons m l ih =>
    rw [List.map_cons,applyProg,unpack_xor,ih,run,run,List.foldr_cons,add_smul,← mask_eq x f m]
    split <;> simp [pow_unit,run]

theorem calc_cat (x : ℕ) (ps : List Program) :
    unpack k (applyProg x ps.flatten) = (ps.map (fun p => unpack k (applyProg x p))).sum := by
  have he (p q : Program) :
      unpack k (applyProg x (p++q)) = unpack k (applyProg x p) + unpack k (applyProg x q) := by
    induction p with
    | nil => simp [applyProg]
    | cons a p ih => simp only [List.cons_append,applyProg,unpack_xor,ih,add_assoc]
  induction ps with
  | nil => simp [applyProg]
  | cons a ps ih => rw [List.flatten_cons,he,ih,List.map_cons,List.sum_cons]

theorem calc_ok (x : ℕ) (f : α → ℕ) (v : Forms α k) :
    unpack k (applyProg x (compile f v)) =
      fun j => run (fun i => if x.testBit (f i) then 1 else 0) (v j) := by
  rw [compile,calc_cat,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,calc_row]
  exact vec_units _

def idx : Pin d e → ℕ
  | .inl (.inr i) => i.val
  | .inl (.inl i) => d+i.val
  | .inr (.inr i) => d+e+i.val
  | .inr (.inl i) => d+e+(d+i.val)

def arg (d e : ℕ) (x y : RawWord) :=
  catBits (d+e) (catBits d x.2 x.1) (catBits d y.2 y.1)

theorem arg_eq (s : Family d e) (x y : RawWord) (v : Forms (Pin d e) k) :
    unpack k (applyProg (arg d e x y) (compile idx v)) = answer s v (readH s x) (readH s y) := by
  rw [calc_ok]
  funext j
  apply congrArg (fun f => run f (v j))
  funext i
  rcases i with (i|i)|(i|i)
  · rw [arg,idx,catBits_low _ _ (by omega),catBits_high]; rfl
  · rw [arg,idx,catBits_low _ _ (by omega),catBits_low _ _ i.isLt]; rfl
  · rw [arg,idx,catBits_high,catBits_high]; rfl
  · rw [arg,idx,catBits_high,catBits_low _ _ i.isLt]; rfl

abbrev PairCode := Program × Program

def encode (b : Spec d e h k) : PairCode := (compile idx b.z,compile idx b.u)

def runCode (d e : ℕ) (p : PairCode) : Function2 := fun x y =>
  (applyProg (arg d e x y) p.1,applyProg (arg d e x y) p.2)

theorem encoded (b : Spec d e h k) {p : PairCode} (hp : encode b = p) :
    Represents r (b.term r) (runCode d e p) := by
  subst p
  intro x y
  simp only [runCode,encode,pr,arg_eq A.s]
  rfl

#print axioms encoded

end Gruppen2048.Binary.Fourth.Layer.Fast
