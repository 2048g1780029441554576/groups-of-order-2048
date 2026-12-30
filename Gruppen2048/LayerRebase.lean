module

public import Gruppen2048.LayerMidVary

/-! Führt dieselbe Restscherung mit derselben Funktion w über allen
Elternteilen aus. Die Änderung der Elternfaktoren hebt sich weg. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {G H : Type} [Group G] [Group H] {d e h k : ℕ}

theorem Chart.realize (D : Chart G H h) (j : H ≃* H) (w : H → Vec h)
    (hw : ∀ x y, D.factor x y + w (x*y) = w x + w y + D.factor (j x) (j y)) :
    ∃ i : G ≃* G, Above D D i j w := by
  let f (x : G) := D.j (D.z x + w (D.π x)) * D.s (j (D.π x))
  let g (x : G) := D.j (D.z x - w (j.symm (D.π x))) * D.s (j.symm (D.π x))
  have hπ (x) : D.π (f x) = j (D.π x) := by simp [f,D.ker,D.sec]
  have hz (x) : D.z (f x) = D.z x + w (D.π x) := by simp [f,D.coord,D.norm]
  have hi (x) : g (f x) = x := by simp [g,hπ,hz,D.split]
  have hj (x) : f (g x) = x := by simp [f,g,D.ker,D.sec,D.coord,D.norm,D.split]
  have hm (x y) : f (x*y) = f x * f y := by
    have hp : D.π (f (x*y)) = D.π (f x * f y) := by simp only [map_mul,hπ]
    have he : D.z (f (x*y)) = D.z (f x * f y) := by
      rw [hz,D.z_mul,map_mul,D.z_mul,hz,hz,hπ,hπ,add_assoc _ (D.factor _ _),hw]
      abel
    exact (D.split _).symm.trans (by rw [hp,he,D.split])
  exact ⟨{ toFun := f, invFun := g, left_inv := hi, right_inv := hj, map_mul' := hm },hπ,hz⟩

variable {A : Datum d e h} {r : Next A k} {a : Vec d →ₗ[F] Vec e}
    {w : Twist A.s → Vec h} {g : Pair d → Vec h}

theorem rebase {i : Layers.Model (A.law g) ≃* Layers.Model (A.law g)}
    (hi : Above (parent A g) (parent A g) i (midMove A.s a) w)
    (f : Pair d → Vec h) :
    ∃ j, Above (parent A f) (parent A f) j (midMove A.s a) w := by
  obtain ⟨l,rfl⟩ : ∃ l, f = g + l := ⟨f-g,(add_sub_cancel _ _).symm⟩
  apply Chart.realize
  intro x y
  have he (z) : first A.s (midMove A.s a z) = first A.s z := rfl
  rw [factor_shift,factor_shift,he,he,add_right_comm,hi.shift,add_assoc]

#print axioms rebase

end Gruppen2048.Binary.Fourth.Layer
