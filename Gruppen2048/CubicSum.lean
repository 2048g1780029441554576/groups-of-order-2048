module

public import Gruppen2048.CubicBase

/-! Additive Struktur der dreilinearen Ausdrücke und eine Normalform,
bei der nur geordnete Indizes als Koeffizienten vorkommen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ} {f g f' g' : Cubic d h}

theorem IsTri.zero : IsTri (0 : Cubic d h) := by
  constructor <;> intros <;> simp

theorem IsTri.add (u : IsTri f) (v : IsTri g) : IsTri (f+g) := by
  constructor
  · intro x x' y z
    simp only [Pi.add_apply,u.left,v.left]
    abel
  · intro x y y' z
    simp only [Pi.add_apply,u.mid,v.mid]
    abel
  · intro x y z z'
    simp only [Pi.add_apply,u.right,v.right]
    abel

theorem Ordered.zero : Ordered (0 : Cubic d h) := by
  intro i j k _
  rfl

theorem Ordered.add (u : Ordered f) (v : Ordered g) : Ordered (f+g) := by
  intro i j k h
  simp only [Pi.add_apply,u i j k h,v i j k h,zero_add]

theorem Sorting.zero : Sorting (0 : Cubic d h) 0 :=
  ⟨Equivalent.refl _,IsTri.zero,Ordered.zero⟩

theorem Sorting.add (u : Sorting f f') (v : Sorting g g') : Sorting (f+g) (f'+g') :=
  ⟨u.1.add v.1,u.2.1.add v.2.1,u.2.2.add v.2.2⟩

theorem sort_sum {I : Type} (s : Finset I) (f : I → Cubic d h)
    (u : ∀ i, ∃ g, Sorting (f i) g) : ∃ g, Sorting (∑ i ∈ s, f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨_,Sorting.zero⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨t,ht⟩ := u i
    rw [Finset.sum_insert hi]
    exact ⟨_,ht.add hg⟩

theorem tri_atom (i j k : Fin d) (a : Vec h) : IsTri (atom i j k a) := by
  constructor <;> intros <;> simp only [atom,Pi.add_apply,add_mul,mul_add,add_smul]

theorem ordered_atom {i j k : Fin d} (hij : i ≤ j) (hjk : j ≤ k) (a : Vec h) :
    Ordered (atom i j k a) := by
  intro l m n hn
  by_cases hi : l = i
  · by_cases hj : m = j
    · by_cases hk : n = k
      · exact absurd (by subst l m n; exact ⟨hij,hjk⟩) hn
      · simp [atom,unit,hk]
    · simp [atom,unit,hj]
  · simp [atom,unit,hi]

theorem obstruction_add (f g : Cubic d h) (x y : Vec d) :
    obstruction (f+g) x y = obstruction f x y + obstruction g x y := by
  simp only [obstruction,Pi.add_apply]
  abel

end Gruppen2048.Binary.Third
