module

public import Gruppen2048.CubicLineLaw

/-!
# Faktorisierung quadratischer Skalarfunktionen längs einer Linearform

Eine skalare Funktion heißt hier quadratisch, wenn ihre Polarform im ersten
Argument additiv ist. Verschwindet eine solche Funktion auf der affinen
Hyperebene `l = 1`, so hat sie die Gestalt `b + l * b`. Verschwindet sie auf
der Hyperebene `l = 0`, so hat sie die Gestalt `l * b`. Dabei ist `b` jeweils
eine Linearform.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Die Polarform von `f` ist additiv im ersten Argument. -/
def quadScalar (f : Vec d → F) : Prop :=
  ∀ x y z, f (x + y + z) - f (x + y) - f z =
    (f (x + z) - f x - f z) + (f (y + z) - f y - f z)

/-- Im Primkörper mit zwei Elementen ist jedes Doppelte null. -/
theorem quadScalar_double (u : F) : u + u = 0 := by
  rcases scalar_cases u with h | h
  · subst h
    exact add_zero 0
  · subst h
    first
      | decide
      | rfl

/-- Im Primkörper mit zwei Elementen ist jedes Element sein eigenes Negatives. -/
theorem quadScalar_neg (u : F) : -u = u :=
  neg_eq_of_add_eq_zero_left (quadScalar_double u)

/-- Eine von null verschiedene Linearform nimmt den Wert eins an. -/
theorem quadScalar_exists_one (l : Covec d) (hl : l ≠ 0) :
    ∃ z : Vec d, l z = 1 := by
  by_contra hne
  apply hl
  apply LinearMap.ext
  intro z
  rcases scalar_cases (l z) with hz | hz
  · first
      | exact hz
      | simpa using hz
  · exact (hne ⟨z, hz⟩).elim

/-- Verschwindet eine quadratische Funktion auf `l = 1`, so ist sie von der
Gestalt `b + l * b` mit einer Linearform `b`. -/
theorem quadScalar_cut (l : Covec d) (hl : l ≠ 0) (f : Vec d → F)
    (hq : quadScalar f) (h : ∀ x, l x = 1 → f x = 0) :
    ∃ b : Covec d, ∀ x, f x = b x + l x * b x := by
  obtain ⟨z, hz⟩ := quadScalar_exists_one l hl
  have hfz : f z = 0 := h z hz
  -- Als Linearform dient die Polarform mit festem zweiten Argument `z`.
  refine ⟨lineAdditive (fun x => f (x + z) - f x - f z)
    (fun x y => hq x y z), fun x => ?_⟩
  change f x = (f (x + z) - f x - f z) + l x * (f (x + z) - f x - f z)
  rcases scalar_cases (l x) with hx | hx
  · -- Hier liegt `x + z` auf der affinen Hyperebene `l = 1`.
    have hlxz : l (x + z) = 1 := by
      calc l (x + z) = l x + l z := map_add l x z
        _ = 0 + 1 := by rw [hx, hz]
        _ = 1 := zero_add 1
    have hxz : f (x + z) = 0 := h (x + z) hlxz
    rw [hxz, hfz, hx, zero_mul, add_zero, sub_zero, zero_sub]
    exact (quadScalar_neg (f x)).symm
  · -- Hier verschwindet `f x`, und rechts steht ein Doppeltes.
    rw [h x hx, hx, one_mul]
    exact (quadScalar_double _).symm

/-- Verschwindet eine quadratische Funktion auf `l = 0`, so ist sie das
Produkt von `l` mit einer Linearform `b`. -/
theorem quadScalar_mul (l : Covec d) (hl : l ≠ 0) (f : Vec d → F)
    (hq : quadScalar f) (h : ∀ x, l x = 0 → f x = 0) :
    ∃ b : Covec d, ∀ x, f x = l x * b x := by
  obtain ⟨z, hz⟩ := quadScalar_exists_one l hl
  -- Die Polarform wird um das Vielfache `f z * l` korrigiert.
  have hadd : ∀ x y : Vec d,
      (f (x + y + z) - f (x + y) - f z) + f z * l (x + y) =
        ((f (x + z) - f x - f z) + f z * l x) +
          ((f (y + z) - f y - f z) + f z * l y) := by
    intro x y
    have hxy : f (x + y + z) - f (x + y) - f z =
        (f (x + z) - f x - f z) + (f (y + z) - f y - f z) := hq x y z
    rw [hxy, map_add, mul_add]
    exact add_add_add_comm _ _ _ _
  refine ⟨lineAdditive (fun x => (f (x + z) - f x - f z) + f z * l x) hadd,
    fun x => ?_⟩
  change f x = l x * ((f (x + z) - f x - f z) + f z * l x)
  rcases scalar_cases (l x) with hx | hx
  · -- Auf der Hyperebene selbst verschwinden beide Seiten.
    rw [h x hx, hx, zero_mul]
  · -- Außerhalb liegt `x + z` auf der Hyperebene `l = 0`.
    have hlxz : l (x + z) = 0 := by
      calc l (x + z) = l x + l z := map_add l x z
        _ = 1 + 1 := by rw [hx, hz]
        _ = 0 := quadScalar_double 1
    have hxz : f (x + z) = 0 := h (x + z) hlxz
    rw [hxz, hx, one_mul, mul_one, zero_sub, sub_add_cancel]
    exact (quadScalar_neg (f x)).symm

/-- Jedes skalare Bild eines Tensors mit quadratischen Bildern ist
quadratisch. -/
theorem quadScalar_image (t : TensorFn d) (hq : tensorIn t ⊤)
    (U : Target d →ₗ[F] F) : quadScalar (fun x => U (t x)) := by
  obtain ⟨a, -, ha⟩ := hq (fromField ∘ₗ U)
  have hv : ∀ u : Vec d, U (t u) = diag a u 0 :=
    fun u => (congrFun (ha u) 0).symm
  intro x y z
  have h : diag a (x + y + z) 0 - diag a (x + y) 0 - diag a z 0 =
      (diag a (x + z) 0 - diag a x 0 - diag a z 0) +
        (diag a (y + z) 0 - diag a y 0 - diag a z 0) :=
    congrFun (pol_diag_add a x y z) 0
  change U (t (x + y + z)) - U (t (x + y)) - U (t z) =
    (U (t (x + z)) - U (t x) - U (t z)) +
      (U (t (y + z)) - U (t y) - U (t z))
  simp only [hv]
  exact h

end Gruppen2048.Binary.Third
