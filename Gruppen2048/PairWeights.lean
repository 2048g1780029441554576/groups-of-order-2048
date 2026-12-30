module

public import Gruppen2048.Distribution
public import Gruppen2048.Conjugacy

/-!
# Auswertung der einzelnen Kernmatrizen

Die Zeilen und die Spalten der Matrix sind in der Reihenfolge der beiden
Vertreterlisten angeordnet. Daraus ergibt sich die Bahnenzahl auch direkt,
ohne vorheriges Zusammenfassen nach gleichen Kerndimensionen.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d k : ℕ}

def sumRow (v r : List ℕ) : ℕ := (List.zipWith (fun w e => w * 2 ^ e) v r).sum

def sumMatrix (u v : List ℕ) (rows : List (List ℕ)) : ℕ :=
  (List.zipWith (fun w r => w * sumRow v r) u rows).sum

private theorem zip_maps {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ)
    (xs : List α) : List.zipWith f (xs.map g) (xs.map h) = xs.map (fun x => f (g x) (h x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

noncomputable def nullityMatrix (xs : List (BasisChange d × ℕ))
    (ys : List (BasisChange k × ℕ)) : List (List ℕ) :=
  xs.map (fun x => ys.map (fun y => nullity (x.1, y.1)))

theorem mass_matrix {xs : List (BasisChange d × ℕ)} {ys : List (BasisChange k × ℕ)}
    (hx : ClassList xs) (hy : ClassList ys) :
    mass d k = sumMatrix (xs.map Prod.snd) (ys.map Prod.snd) (nullityMatrix xs ys) := by
  rw [mass_reps xs ys hx hy, sumMatrix, nullityMatrix, zip_maps]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [sumRow, zip_maps, ← List.sum_map_mul_left]
  simp only [fixed_eq_pow, nullity, Nat.mul_assoc]

def Realizes (d k : ℕ) (u v : List ℕ) (rows : List (List ℕ)) : Prop :=
  ∃ (xs : List (BasisChange d × ℕ)) (ys : List (BasisChange k × ℕ)),
    ClassList xs ∧ ClassList ys ∧ xs.map Prod.snd = u ∧ ys.map Prod.snd = v ∧
    nullityMatrix xs ys = rows

theorem count_from_matrix {n : ℕ} {u v : List ℕ} {rows : List (List ℕ)}
    (h : Realizes d k u v rows) (hs : sumMatrix u v rows = n * (frames d d * frames k k)) :
    Nat.card (AllTypes d k) = n := by
  obtain ⟨xs,ys,hx,hy,rfl,rfl,rfl⟩ := h
  exact all_types_of_mass ((mass_matrix hx hy).trans hs)

end Gruppen2048.Binary
