module

public import Gruppen2048.Bits
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! Die Assoziativitätsbedingung für die dritte Schicht. Koeffizienten
liegen in einem elementarabelschen Raum. Die Reihenfolge der drei
Argumente ist vor dem Übergang zu den formalen Polynomen wesentlich. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

abbrev Cubic (d h : ℕ) := Vec d → Vec d → Vec d → Vec h
abbrev Cochain (d h : ℕ) := Vec d → Vec d → Vec h

def delta (c : Cochain d h) : Cubic d h :=
  fun x y z => c x y + c (x+y) z + c x (y+z) + c y z

def Boundary (f : Cubic d h) : Prop := ∃ c, delta c = f

def Equivalent (f g : Cubic d h) : Prop := Boundary (f + g)

def obstruction (f : Cubic d h) (x y : Vec d) : Vec h :=
  f x x y + f x y x + f y x x

structure IsTri (f : Cubic d h) : Prop where
  left : ∀ x x' y z, f (x+x') y z = f x y z + f x' y z
  mid : ∀ x y y' z, f x (y+y') z = f x y z + f x y' z
  right : ∀ x y z z', f x y (z+z') = f x y z + f x y z'

def Ordered (f : Cubic d h) : Prop :=
  ∀ i j k : Fin d, ¬ (i ≤ j ∧ j ≤ k) → f (unit i) (unit j) (unit k) = 0

def atom (i j k : Fin d) (a : Vec h) : Cubic d h :=
  fun x y z => (x i * y j * z k) • a

def Sorting (f g : Cubic d h) : Prop := Equivalent f g ∧ IsTri g ∧ Ordered g

theorem twice (x : Vec h) : x + x = 0 := by
  have ht : (1 + 1 : F) = 0 := by decide
  calc
    x + x = (1 + 1 : F) • x := by rw [add_smul,one_smul]
    _ = 0 := by rw [ht,zero_smul]

theorem twice_cub (f : Cubic d h) : f + f = 0 := by
  funext x y z
  exact twice _

theorem delta_add (a b : Cochain d h) : delta (a+b) = delta a + delta b := by
  funext x y z
  simp only [delta,Pi.add_apply]
  abel

theorem Boundary.zero : Boundary (0 : Cubic d h) := by
  refine ⟨0,?_⟩
  funext x y z
  simp [delta]

theorem Boundary.add {f g : Cubic d h} (hf : Boundary f) (hg : Boundary g) : Boundary (f+g) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact ⟨_,delta_add a b⟩

namespace Equivalent

variable {f g l : Cubic d h}

theorem refl (f : Cubic d h) : Equivalent f f := by
  rw [Equivalent,twice_cub]
  exact Boundary.zero

theorem symm (u : Equivalent f g) : Equivalent g f := by
  rw [Equivalent,add_comm]
  exact u

theorem trans (u : Equivalent f g) (v : Equivalent g l) : Equivalent f l := by
  have ht := Boundary.add u v
  rwa [← add_assoc,add_assoc f g g,twice_cub,add_zero] at ht

theorem add {f' g' : Cubic d h} (u : Equivalent f g) (v : Equivalent f' g') :
    Equivalent (f+f') (g+g') := by
  rw [Equivalent,add_add_add_comm]
  exact Boundary.add u v

theorem boundary_iff (u : Equivalent f g) : Boundary f ↔ Boundary g := by
  constructor
  · intro h
    have hu := h.add u
    rwa [← add_assoc,twice_cub,zero_add] at hu
  · intro h
    have hu := h.add u.symm
    rwa [← add_assoc,twice_cub,zero_add] at hu

end Equivalent

end Gruppen2048.Binary.Third
