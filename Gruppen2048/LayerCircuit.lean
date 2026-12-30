module

public import Gruppen2048.LayerANF

/-! Ein einziges polynomielles Wort kann auf Körperwerten oder
symbolisch auf Variablenmengen ausgewertet werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF

open Third

variable {α : Type} {d e h k n : ℕ}

abbrev Expr (α : Type) := List (List α)
abbrev Forms (α : Type) (k : ℕ) := Fin k → Expr α

def run (f : α → F) (e : Expr α) :=
  e.foldr (fun m a => m.foldr (fun i b => f i * b) 1 + a) 0

def sub (f : α → Poly) (e : Expr α) : Poly :=
  e.foldr (fun m a => m.foldr (fun i b => times (f i) b) [0] ++ a) []

theorem ev_sub (x : Vec n) (f : α → Poly) (e : Expr α) :
    ev x (sub f e) = run (fun i => ev x (f i)) e := by
  have he (m : List α) : ev x (m.foldr (fun i b => times (f i) b) [0]) =
      m.foldr (fun i b => ev x (f i) * b) 1 := by
    induction m with
    | nil => exact ev_one x
    | cons i m ih => simp only [List.foldr_cons,ev_times,ih]
  induction e with
  | nil => rfl
  | cons m e ih => simp only [sub,run,List.foldr_cons,ev_plus,he] at *; rw [ih]

def plus (u v : Wires d) : Wires d := fun i => u i ++ v i
def prod (u v : Wires d) : Wires d := fun i => times (u i) (v i)
def zero (d : ℕ) : Wires d := fun _ => []
def eqw (u v : Wires d) : Bool := decide (∀ i, vanish (u i ++ v i) = true)

theorem read_eq (x : Vec n) {u v : Wires d} (h : eqw u v = true) : read x u = read x v :=
  funext fun i => eq_of_vanish x (of_decide_eq_true h i)

@[simp] theorem read_plus (x : Vec n) (u v : Wires d) :
    read x (plus u v) = read x u + read x v := funext fun _ => ev_plus _ _ _
@[simp] theorem read_prod (x : Vec n) (u v : Wires d) :
    read x (prod u v) = fun i => read x u i * read x v i := funext fun _ => ev_times _ _ _
@[simp] theorem read_zero (x : Vec n) (d : ℕ) : read x (zero d) = 0 := rfl

abbrev Word (d e : ℕ) := Wires e × Wires d
abbrev Pin (d e : ℕ) := (Fin e ⊕ Fin d) ⊕ (Fin e ⊕ Fin d)

def plug (u v : Word d e) : Pin d e → Poly :=
  Sum.elim (Sum.elim u.1 u.2) (Sum.elim v.1 v.2)

def word (s : Family d e) (x : Vec n) (u : Word d e) : Twist s := (read x u.1, read x u.2)
def out (p : Forms (Pin d e) k) (u v : Word d e) : Wires k := fun i => sub (plug u v) (p i)

def answer (s : Family d e) (p : Forms (Pin d e) k) (u v : Twist s) : Vec k :=
  fun i => run (Sum.elim (Sum.elim u.1 u.2) (Sum.elim v.1 v.2)) (p i)

theorem read_out (s : Family d e) (x : Vec n) (p : Forms (Pin d e) k) (u v : Word d e) :
    read x (out p u v) = answer s p (word s x u) (word s x v) := by
  funext i
  rw [read,out,ev_sub,answer]
  apply congrArg (fun f => run f (p i))
  funext j
  rcases j with (j|j)|(j|j) <;> rfl

def gate (p : Forms (Fin d ⊕ Fin e) k) (u : Wires d) (v : Wires e) : Wires k :=
  fun i => sub (Sum.elim u v) (p i)
def applyGate (p : Forms (Fin d ⊕ Fin e) k) (u : Vec d) (v : Vec e) : Vec k :=
  fun i => run (Sum.elim u v) (p i)

theorem read_gate (x : Vec n) (p : Forms (Fin d ⊕ Fin e) k) (u : Wires d) (v : Wires e) :
    read x (gate p u v) = applyGate p (read x u) (read x v) := by
  funext i
  rw [read,gate,ev_sub,applyGate]
  apply congrArg (fun f => run f (p i))
  funext j
  cases j <;> rfl

end Gruppen2048.Binary.Fourth.Layer.ANF
