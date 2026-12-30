module

public import Gruppen2048.PcTreeRoute

/-! Zugriff auf explizit vorbereitete Nachschlagetabellen. -/

@[expose] public section

namespace Gruppen2048.PC.Mark
def LookupOf {α : Type} (f : ℕ → Option α) (xs : List α) : Prop := ∀ i : ℕ, f i = xs[i]?
abbrev FastLine := ℕ → Option (ℕ × ℕ)
abbrev FastTable := List FastLine
def GoodTable (fs : FastTable) (as : LineTable) : Prop := List.Forall₂ LookupOf fs as
def fastWitness (f : FastLine) (s : List ℕ) (y i : ℕ) : Bool :=
  match f i with
  | some p => p.2 == y && s.contains p.1
  | none => false
def fastWitnesses (f : FastLine) (s : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | y :: t, i :: js => fastWitness f s y i && fastWitnesses f s t js
  | [], _ :: _ => false
  | _ :: _, [] => false
theorem fastWitnesses_eq {f : FastLine} {a : List (ℕ × ℕ)} (h : LookupOf f a) (s t js : List ℕ) :
    fastWitnesses f s t js = carryWitnesses a s t js := by
  induction t generalizing js with
  | nil => cases js <;> rfl
  | cons y ys ih =>
    cases js with
    | nil => rfl
    | cons i is' =>
      rw [fastWitnesses, carryWitnesses, ih]
      unfold fastWitness carryWitness
      rw [h i]
      cases a[i]? <;> rfl

theorem GoodTable.nil : GoodTable [] [] := List.Forall₂.nil

theorem GoodTable.cons {fs : FastTable} {as : LineTable} {f : FastLine}
    {a : List (ℕ × ℕ)} (hl : LookupOf f a) (hs : GoodTable fs as) :
    GoodTable (f :: fs) (a :: as) := List.Forall₂.cons hl hs

end Gruppen2048.PC.Mark
