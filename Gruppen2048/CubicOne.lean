module

public import Gruppen2048.CubicCompatible
public import Mathlib.Tactic.Abel

/-! Verträglichkeit bei einer Wirkung vom Rang eins: Faktorisiert die Wirkung
über eine Linearform l, so ist die Verträglichkeit gleichwertig dazu, dass die
quadratische Abbildung nach Anwendung von S die Gestalt (1 + l) b mit einer
linearen Abbildung b besitzt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- In Charakteristik zwei folgt aus verschwindender Summe die Gleichheit. -/
theorem line_eq_of_add {u v : Vec h} (huv : u + v = 0) : u = v := by
  calc
    u = u + (v + v) := by rw [twice v, add_zero]
    _ = (u + v) + v := (add_assoc u v v).symm
    _ = v := by rw [huv, zero_add]

/-- Ein doppelt auftretender äußerer Summand hebt sich weg. -/
theorem line_cancel_outer (u p : Vec h) : p = u + p + u := by
  rw [add_comm u p, add_assoc, twice u, add_zero]

/-- Die Quadratabbildung einer Summe enthält genau die beiden Kreuzterme. -/
theorem line_quad_add (s : Family d e) (x y : Vec d) :
    quad s (x + y) =
      quad s x + quad s y + (cross s x y + cross s y x) := by
  simp only [quad, cross_split_left, cross_split_right]
  abel

/-- Polarisierung der quadratischen Abbildung nach Anwendung von S. -/
theorem line_quad_polar (s : Family d e) (S : Vec e →ₗ[F] Vec h) (x y : Vec d) :
    S (cross s x y + cross s y x) =
      S (quad s (x + y)) + (S (quad s x) + S (quad s y)) := by
  have hsum : S (quad s (x + y)) =
      (S (quad s x) + S (quad s y)) + S (cross s x y + cross s y x) := by
    simp only [line_quad_add, map_add]
  rw [hsum]
  exact line_cancel_outer _ _

/-- Die Polarform bei festgehaltenem zweiten Argument als lineare Abbildung. -/
noncomputable def linePolar (s : Family d e) (S : Vec e →ₗ[F] Vec h) (a : Vec d) :
    Vec d →ₗ[F] Vec h where
  toFun x := S (cross s x a + cross s a x)
  map_add' x y := by
    simp only [cross_split_left, cross_split_right, map_add]
    abel
  map_smul' c x := by
    rcases scalar_cases c with rfl | rfl
    · simp [cross]
    · simp only [one_smul, RingHom.id_apply]

/-- Die Vektoridentität hinter der Rückrichtung, komponentenweise geprüft. -/
theorem line_identity (c k : F) (u v : Vec h) :
    ((u + v) + (c + k) • (u + v) + ((u + c • u) + (v + k • v))) +
      (c • ((u + v) + (c + k) • (u + v) + ((u + c • u) + (v + k • v))) +
        k • (u + c • u)) = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  generalize u i = p
  generalize v i = q
  rcases scalar_cases c with rfl | rfl <;>
    rcases scalar_cases k with rfl | rfl <;>
    rcases scalar_cases p with rfl | rfl <;>
    rcases scalar_cases q with rfl | rfl <;>
    decide

/-- Faktorisiert die Wirkung über eine nichttriviale Linearform l, so ist die
Verträglichkeit gleichwertig zur Darstellung S (quad s x) = b x + l x • b x
mit einer linearen Abbildung b. -/
theorem compatible_line_iff (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (l : Vec d →ₗ[F] F) (a : Vec d) (ha : l a = 1)
    (hb : ∀ x w, B x w = l x • S w) :
    Compatible s S B ↔
      ∃ b : Vec d →ₗ[F] Vec h, ∀ x, S (quad s x) = b x + l x • b x := by
  constructor
  · intro hc
    refine ⟨linePolar s S a, fun x => ?_⟩
    -- Die Verträglichkeit wird an der Stelle (x, a) ausgewertet.
    have k : S (cross s x a + cross s a x) +
        (l x • S (cross s x a + cross s a x) + l a • S (quad s x)) = 0 := by
      have q := hc x a
      simp only [hb] at q
      exact q
    rw [ha, one_smul] at k
    change S (quad s x) = S (cross s x a + cross s a x) +
      l x • S (cross s x a + cross s a x)
    rcases scalar_cases (l x) with hx | hx
    · -- Auf dem Kern von l stimmt die Quadratabbildung mit b überein.
      rw [hx, zero_smul, zero_add] at k
      rw [hx, zero_smul, add_zero]
      exact (line_eq_of_add k).symm
    · -- Außerhalb des Kerns verschwindet die Quadratabbildung.
      rw [hx, one_smul, ← add_assoc,
        twice (S (cross s x a + cross s a x)), zero_add] at k
      rw [hx, one_smul, twice (S (cross s x a + cross s a x))]
      exact k
  · rintro ⟨b, hq⟩
    intro x y
    -- Alle Terme werden durch b und l ausgedrückt.
    have goal : S (cross s x y + cross s y x) +
        (l x • S (cross s x y + cross s y x) + l y • S (quad s x)) = 0 := by
      rw [line_quad_polar s S x y, hq (x + y), hq x, hq y]
      simp only [map_add]
      exact line_identity _ _ _ _
    simp only [hb]
    exact goal

/-- Bei verträglicher Wirkung vom Rang eins verschwindet die quadratische
Abbildung nach Anwendung von S auf der affinen Hyperebene l = 1. -/
theorem compatible_line_quad_zero (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (l : Vec d →ₗ[F] F)
    (hb : ∀ x w, B x w = l x • S w) (hc : Compatible s S B)
    (x : Vec d) (hx : l x = 1) : S (quad s x) = 0 := by
  obtain ⟨b, hq⟩ := (compatible_line_iff s S B l x hx hb).mp hc
  rw [hq x, hx, one_smul, twice (b x)]

end Gruppen2048.Binary.Third
