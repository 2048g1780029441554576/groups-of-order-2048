module

public import Gruppen2048.CubicMiddle
public import Mathlib.Tactic.Choose

/-! Normierte Schnitte der Projektion `point : G → Vec d` einer
dreistufigen Gruppe. Der zugehörige Kozyklus nimmt Werte in der
abelschen Mittelschicht an, und seine Projektion auf die zweite Schicht
ist das Kreuzprodukt `cross s` des Elternobjekts. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Frame

variable {G : Type} [Group G] {d e h : ℕ} {s : Family d e}

/-- Das Kreuzprodukt verschwindet, wenn das linke Argument null ist.
Dies folgt direkt aus dem Einselement der verdrehten Gruppe. -/
theorem section_cross_zero (y : Vec d) : cross s 0 y = 0 := by
  have key : ∀ u : Twist s, (0 : Vec e) + u.1 + cross s 0 u.2 = u.1 := by
    intro u
    have hu := congrArg (fun z : Twist s => z.1) (one_mul u)
    exact hu
  have hm := key (0,y)
  change (0 : Vec e) + 0 + cross s 0 y = 0 at hm
  rw [add_zero, zero_add] at hm
  exact hm

variable (A : Frame G s h)

/-- Erste Komponente eines Produkts im Elternobjekt. -/
theorem section_fst_mul (g k : G) :
    (A.q (g * k)).1 =
      (A.q g).1 + (A.q k).1 + cross s (A.q g).2 (A.q k).2 := by
  have hm := congrArg (fun z : Twist s => z.1) (map_mul A.q g k)
  exact hm

/-- Erste Komponente eines Elements der Mittelschicht. -/
theorem section_fst_j (a : A.Middle) : (A.q (A.j a)).1 = A.proj a := by
  have hm := congrArg (fun z : Twist s => z.1) (A.q_j a)
  exact hm

/-- Elemente der Mittelschicht liegen über dem Nullpunkt. -/
theorem section_point_j (a : A.Middle) : A.point (A.j a) = 0 :=
  (A.j_range (A.j a)).1 ⟨a,rfl⟩

/-- Zweite Komponente eines Elements der Mittelschicht. -/
theorem section_snd_j (a : A.Middle) : (A.q (A.j a)).2 = 0 :=
  A.section_point_j a

/-- Linksmultiplikation mit der Mittelschicht ändert den Punkt nicht. -/
theorem section_point_j_mul (a : A.Middle) (g : G) :
    A.point (A.j a * g) = A.point g := by
  rw [A.point_mul, A.section_point_j, zero_add]

/-- Zwei Elemente über demselben Punkt unterscheiden sich um ein Element
der Mittelschicht. -/
theorem section_exists_j_mul {g k : G} (hgk : A.point g = A.point k) :
    ∃ a : A.Middle, A.j a * k = g := by
  have hz : A.point (g * k⁻¹) = 0 := by
    have hm := A.point_mul (g * k⁻¹) k
    rw [inv_mul_cancel_right, hgk] at hm
    exact add_right_cancel (hm.symm.trans (zero_add _).symm)
  obtain ⟨a,ha⟩ := (A.j_range _).2 hz
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

/-- Jeder Punkt besitzt ein Urbild mit erster Komponente null; über dem
Nullpunkt wird das Einselement gewählt. -/
theorem section_lift (x : Vec d) :
    ∃ g : G, (A.q g).1 = 0 ∧ (A.q g).2 = x ∧ (x = 0 → g = 1) := by
  by_cases hx : x = 0
  · have h1 : A.q 1 = 1 := map_one A.q
    have hf : (A.q 1).1 = 0 := by
      have hm := congrArg (fun z : Twist s => z.1) h1
      exact hm
    have hs : (A.q 1).2 = 0 := by
      have hm := congrArg (fun z : Twist s => z.2) h1
      exact hm
    exact ⟨1, hf, hs.trans hx.symm, fun _ => rfl⟩
  · obtain ⟨g,hg⟩ := A.onto (0,x)
    have hf : (A.q g).1 = 0 := by
      have hm := congrArg (fun z : Twist s => z.1) hg
      exact hm
    have hs : (A.q g).2 = x := by
      have hm := congrArg (fun z : Twist s => z.2) hg
      exact hm
    exact ⟨g, hf, hs, fun hx' => absurd hx' hx⟩

/-- Es gibt einen normierten Schnitt `r` mit Kozyklus `t` in der
Mittelschicht. Die Projektion von `t` ist das Kreuzprodukt, und jedes
Gruppenelement hat eine eindeutige Normalform `j a * r x`. -/
theorem section_exists :
    ∃ (r : Vec d → G) (t : Vec d → Vec d → A.Middle),
      r 0 = 1 ∧
      (∀ x, A.point (r x) = x) ∧
      (∀ x y, r x * r y = A.j (t x y) * r (x + y)) ∧
      (∀ x y, A.proj (t x y) = cross s x y) ∧
      Function.Bijective (fun p : Vec d × A.Middle => A.j p.2 * r p.1) := by
  choose r hr1 hr2 hr0 using A.section_lift
  have hp : ∀ x, A.point (r x) = x := hr2
  -- Der Kozyklus misst die Abweichung des Schnitts von einem Homomorphismus.
  have hd : ∀ x y, ∃ a : A.Middle, A.j a * r (x + y) = r x * r y := by
    intro x y
    have hxy : A.point (r x * r y) = A.point (r (x + y)) := by
      rw [A.point_mul, hp x, hp y, hp (x + y)]
    exact A.section_exists_j_mul hxy
  choose t ht using hd
  refine ⟨r, t, hr0 0 rfl, hp, fun x y => (ht x y).symm, ?_, ?_, ?_⟩
  · -- Vergleich der ersten Komponenten im Elternobjekt.
    intro x y
    have h1 : (A.q (A.j (t x y) * r (x + y))).1 = (A.q (r x * r y)).1 := by
      rw [ht x y]
    rw [A.section_fst_mul (A.j (t x y)) (r (x + y)),
      A.section_fst_mul (r x) (r y), A.section_fst_j, A.section_snd_j,
      section_cross_zero, hr1 (x + y), hr1 x, hr1 y, hr2 x, hr2 y] at h1
    simp only [add_zero, zero_add] at h1
    exact h1
  · -- Injektivität: zuerst stimmen die Punkte überein, dann wird gekürzt.
    rintro ⟨x,a⟩ ⟨y,b⟩ hab
    change A.j a * r x = A.j b * r y at hab
    have hxy : x = y := by
      have h2 : A.point (A.j a * r x) = A.point (A.j b * r y) := by
        rw [hab]
      rw [A.section_point_j_mul a (r x), A.section_point_j_mul b (r y)] at h2
      exact (hp x).symm.trans (h2.trans (hp y))
    subst hxy
    have hj : A.j a = A.j b := mul_right_cancel hab
    have hq : a = b := A.j_inj hj
    subst hq
    rfl
  · -- Surjektivität: Vergleich mit dem Schnitt über demselben Punkt.
    intro g
    have hg : A.point g = A.point (r (A.point g)) := (hp (A.point g)).symm
    obtain ⟨a,ha⟩ := A.section_exists_j_mul hg
    exact ⟨(A.point g,a),ha⟩

end Gruppen2048.Binary.Third.Frame
