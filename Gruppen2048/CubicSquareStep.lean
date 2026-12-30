module

public import Gruppen2048.CubicModel
public import Mathlib.Tactic.Abel

/-!
# Quadrate bei invertierender Wirkung

Es sei `t` ein normierter Kozykel zu den Schichten `L` und der Wirkung `B`.
Gilt `B x = L.square`, so wirkt die Konjugation mit `x` auf dem abelschen
Kern `M` als Inversion. Für ein zentral wirkendes `y`, also `B y = 0`, wird
hier der Wert `t (x+y) (x+y)` durch die Werte von `t` auf `x` und `y`
ausgedrückt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M]

/-! ## Rechnung in einer abelschen Gruppe vom Exponenten vier -/

/-- Die reine Rechnung hinter `square_step`: Aus drei Kozykelgleichungen wird
`r` bestimmt, wenn alle Elemente von `M` durch vier annulliert werden. -/
theorem combine_four (four : ∀ m : M, m + m + (m + m) = 0)
    {a b c f p q r : M}
    (h₁ : c + r - a - p = p + p)
    (h₂ : f + q - p - c = 0)
    (h₃ : c + q - b = b + b) :
    r = a + b + (c - f) := by
  have hq : q = b + b + b - c := by
    calc
      q = (c + q - b) - c + b := by abel
      _ = (b + b) - c + b := by rw [h₃]
      _ = b + b + b - c := by abel
  have hp : p = f + q - c := by
    calc
      p = f + q - c - (f + q - p - c) := by abel
      _ = f + q - c - 0 := by rw [h₂]
      _ = f + q - c := sub_zero _
  have hr : r = p + p + p + a - c := by
    calc
      r = (c + r - a - p) + p + a - c := by abel
      _ = p + p + p + a - c := by rw [h₁]
  -- Einsetzen liefert `a + 9b + 3f - 7c`, was modulo vier zu reduzieren ist.
  rw [hr, hp, hq]
  calc
    f + (b + b + b - c) - c + (f + (b + b + b - c) - c) +
          (f + (b + b + b - c) - c) + a - c =
        a + b + (c - f) + (f + f + (f + f)) + (b + b + (b + b)) +
          (b + b + (b + b)) - (c + c + (c + c)) - (c + c + (c + c)) := by abel
    _ = a + b + (c - f) := by
      simp only [four f, four b, four c, add_zero, sub_zero]

variable {d e h : ℕ} {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M}

/-! ## Die beiden Wirkungen -/

/-- Bei `B x = L.square` ist der Wirkungsterm die Verdopplung. -/
theorem action_square {x : Vec d} (hx : B x = L.square) (a : M) :
    L.inc (B x (L.proj a)) = a + a := by
  rw [hx]
  exact L.dbl a

/-- Bei `B y = 0` verschwindet der Wirkungsterm. -/
theorem action_zero {y : Vec d} (hy : B y = 0) (a : M) :
    L.inc (B y (L.proj a)) = 0 := by
  rw [hy, LinearMap.zero_apply, map_zero]

/-! ## Quadrate -/

/-- Wirkt `x` als Inversion, so hat `t x x` höchstens die Ordnung zwei. -/
theorem square_two (u : L.Law B t) (x : Vec d) (hx : B x = L.square) :
    t x x + t x x = 0 := by
  have hc : t x x + t (x + x) x - t x (x + x) - t x x =
      L.inc (B x (L.proj (t x x))) := u.cocycle x x x
  rw [action_square (L := L) hx, twice x, u.left x, u.right x, add_zero,
    sub_zero, sub_self] at hc
  exact hc.symm

/-- Das Quadrat zu `x + y`, wenn `x` als Inversion und `y` trivial wirkt. -/
theorem square_step (u : L.Law B t) (x y : Vec d)
    (hx : B x = L.square) (hy : B y = 0) :
    t (x + y) (x + y) = t x x + t y y + (t x y - t y x) := by
  have hyz : y + (x + y) = x := by
    rw [add_left_comm, twice y, add_zero]
  -- Kozykelgleichung für `(x, y, x + y)`
  have h₁ : t x y + t (x + y) (x + y) - t x x - t y (x + y) =
      t y (x + y) + t y (x + y) := by
    have hc : t x y + t (x + y) (x + y) - t x (y + (x + y)) - t y (x + y) =
        L.inc (B x (L.proj (t y (x + y)))) := u.cocycle x y (x + y)
    rw [action_square (L := L) hx, hyz] at hc
    exact hc
  -- Kozykelgleichung für `(y, x, y)`
  have h₂ : t y x + t (x + y) y - t y (x + y) - t x y = 0 := by
    have hc : t y x + t (y + x) y - t y (x + y) - t x y =
        L.inc (B y (L.proj (t x y))) := u.cocycle y x y
    rw [action_zero (L := L) hy, add_comm y x] at hc
    exact hc
  -- Kozykelgleichung für `(x, y, y)`
  have h₃ : t x y + t (x + y) y - t y y = t y y + t y y := by
    have hc : t x y + t (x + y) y - t x (y + y) - t y y =
        L.inc (B x (L.proj (t y y))) := u.cocycle x y y
    rw [action_square (L := L) hx, twice y, u.right x, sub_zero] at hc
    exact hc
  exact combine_four (fun m => L.fourth m) h₁ h₂ h₃

/-- Auch `x + y` wirkt als Inversion, wenn `x` dies tut und `y` trivial
wirkt. -/
theorem action_step {x y : Vec d} (hx : B x = L.square) (hy : B y = 0) :
    B (x + y) = L.square := by
  rw [map_add, hx, hy, add_zero]

/-- Der Zuwachs des Quadrats beim Übergang von `x` zu `x + y` hat höchstens
die Ordnung zwei. -/
theorem square_step_two (u : L.Law B t) (x y : Vec d)
    (hx : B x = L.square) (hy : B y = 0) :
    (t y y + (t x y - t y x)) + (t y y + (t x y - t y x)) = 0 := by
  have ha := square_two u (x + y) (action_step hx hy)
  rw [square_step u x y hx hy] at ha
  have hb := square_two u x hx
  calc
    (t y y + (t x y - t y x)) + (t y y + (t x y - t y x)) =
        (t x x + t y y + (t x y - t y x) +
          (t x x + t y y + (t x y - t y x))) - (t x x + t x x) := by abel
    _ = 0 := by rw [ha, hb, sub_zero]

end Gruppen2048.Binary.Third.Layers
