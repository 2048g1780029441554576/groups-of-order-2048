module

public import Gruppen2048.CubicQuadratic
public import Gruppen2048.Bits

/-!
# Lift alternierender Bilinearformen

Jede biadditive Abbildung `b` mit `b x x = 0` ist die Polarform einer
binären quadratischen Abbildung. Als Koeffizienten dienen die Werte von
`b` auf den geordneten Paaren von Einheitsvektoren.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Die Koeffizientenmatrix aus den Werten auf Paaren von Einheitsvektoren. -/
def polarLiftCoeff (b : Vec d → Vec d → Vec h) (p : Pair d) : Vec h :=
  b (unit p.val.1) (unit p.val.2)

theorem polarLiftCoeff_apply (b : Vec d → Vec d → Vec h) (i j : Fin d) (hij : i ≤ j) :
    polarLiftCoeff b ⟨(i, j), hij⟩ = b (unit i) (unit j) := rfl

/-- `bil` ist im ersten Argument additiv. -/
private theorem polarLift_bil_left (a : Pair d → Vec h) (x y z : Vec d) :
    bil a (x + y) z = bil a x z + bil a y z := by
  simp only [bil, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

/-- `bil` ist im zweiten Argument additiv. -/
private theorem polarLift_bil_right (a : Pair d → Vec h) (x y z : Vec d) :
    bil a x (y + z) = bil a x y + bil a x z := by
  simp only [bil, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

/-- Additive Induktion über die Einheitsvektoren. -/
private theorem polarLift_induction (P : Vec d → Prop) (h0 : P 0)
    (he : ∀ i, P (unit i)) (hadd : ∀ x y, P x → P y → P (x + y)) (x : Vec d) : P x := by
  have hx : (∑ i, x i • unit i) = x := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp [unit]
    · intro i hij
      simp [unit, hij]
  rw [← hx]
  refine Finset.sum_induction _ P hadd h0 ?_
  intro i _
  have hb : ∀ r : F, r = 0 ∨ r = 1 := by decide
  rcases hb (x i) with hc | hc
  · rw [hc, zero_smul]
    exact h0
  · rw [hc, one_smul]
    exact he i

/-- Eine additive Abbildung verschwindet bei Null. -/
private theorem polarLift_map_zero (f : Vec d → Vec h)
    (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  calc
    f 0 = f (0 + 0) := by rw [add_zero]
    _ = f 0 + f 0 := hf 0 0
    _ = 0 := twice _

/-- Additive Abbildungen sind durch ihre Werte auf Einheitsvektoren bestimmt. -/
theorem additive_eq_of_units (f g : Vec d → Vec h)
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ i, f (unit i) = g (unit i)) (x : Vec d) : f x = g x := by
  refine polarLift_induction (fun t ↦ f t = g t) ?_ he ?_ x
  · exact (polarLift_map_zero f hf).trans (polarLift_map_zero g hg).symm
  · intro u v hu hv
    have hu' : f u = g u := hu
    have hv' : f v = g v := hv
    change f (u + v) = g (u + v)
    rw [hf, hg, hu', hv']

/-- Eine alternierende biadditive Abbildung ist in Charakteristik zwei symmetrisch. -/
theorem alternating_symm (b : Vec d → Vec d → Vec h)
    (hl : ∀ x y z, b (x + y) z = b x z + b y z)
    (hr : ∀ x y z, b x (y + z) = b x y + b x z)
    (hz : ∀ x, b x x = 0) (x y : Vec d) : b x y = b y x := by
  have hs : b x y + b y x = 0 := by
    have ht := hz (x + y)
    rw [hl, hr, hr, hz, hz, zero_add, add_zero] at ht
    exact ht
  calc
    b x y = b x y + (b y x + b y x) := by rw [twice (b y x), add_zero]
    _ = (b x y + b y x) + b y x := (add_assoc _ _ _).symm
    _ = b y x := by rw [hs, zero_add]

/-- Die gewünschte Gleichung auf Paaren von Einheitsvektoren. -/
private theorem polarLift_units (b : Vec d → Vec d → Vec h)
    (hl : ∀ x y z, b (x + y) z = b x z + b y z)
    (hr : ∀ x y z, b x (y + z) = b x y + b x z)
    (hz : ∀ x, b x x = 0) (i j : Fin d) :
    bil (polarLiftCoeff b) (unit i) (unit j) +
      bil (polarLiftCoeff b) (unit j) (unit i) = b (unit i) (unit j) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [bil_unit_le _ i j hij.le, bil_unit_gt _ j i hij, add_zero,
      polarLiftCoeff_apply]
  · subst hij
    rw [hz (unit i)]
    exact twice _
  · rw [bil_unit_gt _ i j hij, bil_unit_le _ j i hij.le, zero_add,
      polarLiftCoeff_apply]
    exact alternating_symm b hl hr hz (unit j) (unit i)

/-- Die Koeffizientenmatrix `polarLiftCoeff b` hat die Polarform `b`. -/
theorem polarLiftCoeff_spec (b : Vec d → Vec d → Vec h)
    (hl : ∀ x y z, b (x + y) z = b x z + b y z)
    (hr : ∀ x y z, b x (y + z) = b x y + b x z)
    (hz : ∀ x, b x x = 0) (x y : Vec d) :
    bil (polarLiftCoeff b) x y + bil (polarLiftCoeff b) y x = b x y := by
  -- Die symmetrisierte Form ist in beiden Argumenten additiv.
  have hleft : ∀ u v w : Vec d,
      bil (polarLiftCoeff b) (u + v) w + bil (polarLiftCoeff b) w (u + v) =
        (bil (polarLiftCoeff b) u w + bil (polarLiftCoeff b) w u) +
          (bil (polarLiftCoeff b) v w + bil (polarLiftCoeff b) w v) := by
    intro u v w
    rw [polarLift_bil_left, polarLift_bil_right, add_add_add_comm]
  have hright : ∀ w u v : Vec d,
      bil (polarLiftCoeff b) w (u + v) + bil (polarLiftCoeff b) (u + v) w =
        (bil (polarLiftCoeff b) w u + bil (polarLiftCoeff b) u w) +
          (bil (polarLiftCoeff b) w v + bil (polarLiftCoeff b) v w) := by
    intro w u v
    rw [polarLift_bil_left, polarLift_bil_right, add_add_add_comm]
  -- Zuerst wird das erste Argument von den Einheitsvektoren fortgesetzt.
  have hfirst : ∀ (j : Fin d) (u : Vec d),
      bil (polarLiftCoeff b) u (unit j) + bil (polarLiftCoeff b) (unit j) u =
        b u (unit j) := by
    intro j u
    exact additive_eq_of_units
      (fun t ↦ bil (polarLiftCoeff b) t (unit j) + bil (polarLiftCoeff b) (unit j) t)
      (fun t ↦ b t (unit j))
      (fun s t ↦ hleft s t (unit j))
      (fun s t ↦ hl s t (unit j))
      (fun i ↦ polarLift_units b hl hr hz i j) u
  -- Danach folgt die Fortsetzung im zweiten Argument.
  exact additive_eq_of_units
    (fun t ↦ bil (polarLiftCoeff b) x t + bil (polarLiftCoeff b) t x)
    (fun t ↦ b x t)
    (fun s t ↦ hright x s t)
    (fun s t ↦ hr x s t)
    (fun j ↦ hfirst j x) y

/-- Jede alternierende biadditive Abbildung ist die Symmetrisierung einer
oberen Dreiecksform und damit eine Polarform. -/
theorem polar_lift (b : Vec d → Vec d → Vec h)
    (hl : ∀ x y z, b (x + y) z = b x z + b y z)
    (hr : ∀ x y z, b x (y + z) = b x y + b x z)
    (hz : ∀ x, b x x = 0) :
    ∃ a : Pair d → Vec h, ∀ x y, bil a x y + bil a y x = b x y :=
  ⟨polarLiftCoeff b, polarLiftCoeff_spec b hl hr hz⟩

end Gruppen2048.Binary.Third
