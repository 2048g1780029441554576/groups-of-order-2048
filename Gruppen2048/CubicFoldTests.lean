module

public import Gruppen2048.CubicFoldCoeff
public import Mathlib.Tactic.Abel

/-! Das kubische Gesetz muss nur auf Einheitsvektoren geprüft werden.
Der Test ist im zweiten Argument additiv. Im ersten Argument ist die
Abweichung von der Additivität genau eine trilineare Form. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

/-- Die linke Seite des kubischen Gesetzes. -/
def test (t : TensorFn d) (x y : Vec d) : F :=
  (tensorPol t x y).2 + ((tensorPol t x y).1 x + (t x).1 y)

/-- Die trilineare Abweichung des Tests von der Additivität. -/
def three (t : TensorFn d) (x y z : Vec d) : F :=
  (tensorPol t x y).1 z + ((tensorPol t x z).1 y + (tensorPol t y z).1 x)

/-- Induktion über Summen von Einheitsvektoren. -/
theorem test_units_induction (P : Vec d → Prop) (h0 : P 0) (he : ∀ i, P (unit i))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : Vec d) : P x := by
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
  rcases hb (x i) with h | h
  · rw [h, zero_smul]
    exact h0
  · rw [h, one_smul]
    exact he i

/-- Eine additive Funktion verschwindet, wenn sie auf der Basis verschwindet. -/
theorem zero_of_units (f : Vec d → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (he : ∀ i, f (unit i) = 0) (x : Vec d) : f x = 0 := by
  refine test_units_induction (fun x => f x = 0) ?_ he ?_ x
  · have h : f 0 = f 0 + f 0 := by
      have h' := hadd 0 0
      rw [add_zero] at h'
      exact h'
    exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)
  · intro u v hu hv
    change f (u + v) = 0
    have hu' : f u = 0 := hu
    have hv' : f v = 0 := hv
    rw [hadd, hu', hv', add_zero]

/-- Auswertung der ersten Komponente einer Summe. -/
theorem target_add_apply (u v : Target d) (z : Vec d) :
    (u + v).1 z = u.1 z + v.1 z := by
  first
    | rfl
    | simp

/-- Zweite Komponente einer Summe. -/
theorem target_add_snd (u v : Target d) : (u + v).2 = u.2 + v.2 := by
  first
    | rfl
    | simp

/-- Jede Linearform führt die Polarform auf eine gewöhnliche Polarform zurück. -/
theorem testPol_form (t : TensorFn d) (U : Target d →ₗ[F] Vec 1) (a : Coeffs d)
    (ha : ∀ x, diag a x = U (t x)) (x y : Vec d) :
    U (tensorPol t x y) = pol (diag a) x y := by
  simp only [tensorPol, pol, map_sub, ha]

/-- Die Polarform ist symmetrisch. -/
theorem testPol_comm (t : TensorFn d) (x y : Vec d) :
    tensorPol t x y = tensorPol t y x := by
  unfold tensorPol
  rw [add_comm x y, sub_right_comm]

/-- Die Polarform ist im ersten Argument additiv. -/
theorem testPol_left (t : TensorFn d) (hq : tensorIn t ⊤) (x y z : Vec d) :
    tensorPol t (x + y) z = tensorPol t x z + tensorPol t y z := by
  refine form_ext fun U => ?_
  obtain ⟨a, _, ha⟩ := hq U
  rw [map_add U, testPol_form t U a ha (x + y) z, testPol_form t U a ha x z,
    testPol_form t U a ha y z]
  exact pol_diag_add a x y z

/-- Die Polarform ist im zweiten Argument additiv. -/
theorem testPol_right (t : TensorFn d) (hq : tensorIn t ⊤) (x y z : Vec d) :
    tensorPol t x (y + z) = tensorPol t x y + tensorPol t x z :=
  (testPol_comm t x (y + z)).trans <|
    (testPol_left t hq y z x).trans <|
      congrArg₂ (· + ·) (testPol_comm t y x) (testPol_comm t z x)

/-- Zerlegung des Wertes auf einer Summe. -/
theorem testPol_split (t : TensorFn d) (x y : Vec d) :
    t (x + y) = tensorPol t x y + (t x + t y) := by
  unfold tensorPol
  rw [sub_sub, sub_add_cancel]

/-- Der Test ist im zweiten Argument additiv. -/
theorem test_add_right (t : TensorFn d) (hq : tensorIn t ⊤) (x y z : Vec d) :
    test t x (y + z) = test t x y + test t x z := by
  simp only [test, testPol_right t hq, target_add_apply, target_add_snd, map_add]
  abel

/-- Im ersten Argument ist die Abweichung genau die trilineare Form. -/
theorem test_add_left (t : TensorFn d) (hq : tensorIn t ⊤) (x y z : Vec d) :
    test t (x + y) z = test t x z + test t y z + three t x y z := by
  simp only [test, three, testPol_left t hq, testPol_split t, target_add_apply,
    target_add_snd, map_add]
  abel

/-- Additivität der trilinearen Form im ersten Argument. -/
theorem three_add_left (t : TensorFn d) (hq : tensorIn t ⊤) (x x' y z : Vec d) :
    three t (x + x') y z = three t x y z + three t x' y z := by
  simp only [three, testPol_left t hq, target_add_apply, map_add]
  abel

/-- Additivität der trilinearen Form im zweiten Argument. -/
theorem three_add_mid (t : TensorFn d) (hq : tensorIn t ⊤) (x y y' z : Vec d) :
    three t x (y + y') z = three t x y z + three t x y' z := by
  simp only [three, testPol_left t hq, testPol_right t hq, target_add_apply, map_add]
  abel

/-- Additivität der trilinearen Form im dritten Argument. -/
theorem three_add_right (t : TensorFn d) (hq : tensorIn t ⊤) (x y z z' : Vec d) :
    three t x y (z + z') = three t x y z + three t x y z' := by
  simp only [three, testPol_right t hq, target_add_apply, map_add]
  abel

/-- Die trilineare Form verschwindet, wenn sie auf Basistripeln verschwindet. -/
theorem three_zero (t : TensorFn d) (hq : tensorIn t ⊤)
    (h : ∀ i j k : Fin d, three t (unit i) (unit j) (unit k) = 0) (x y z : Vec d) :
    three t x y z = 0 := by
  refine zero_of_units (fun u => three t u y z)
    (fun u u' => three_add_left t hq u u' y z) (fun i => ?_) x
  refine zero_of_units (fun v => three t (unit i) v z)
    (fun v v' => three_add_mid t hq (unit i) v v' z) (fun j => ?_) y
  exact zero_of_units (fun w => three t (unit i) (unit j) w)
    (fun w w' => three_add_right t hq (unit i) (unit j) w w') (fun k => h i j k) z

/-- Das kubische Gesetz gilt genau dann, wenn der Test auf Basispaaren und
die trilineare Form auf Basistripeln verschwinden. -/
theorem tests_iff (t : TensorFn d) (hq : tensorIn t ⊤) :
    tensorLaw t ↔ (∀ i j : Fin d, test t (unit i) (unit j) = 0) ∧
      (∀ i j k : Fin d, three t (unit i) (unit j) (unit k) = 0) := by
  constructor
  · intro h
    have ht : ∀ x y : Vec d, test t x y = 0 := fun x y => h x y
    refine ⟨fun i j => ht (unit i) (unit j), fun i j k => ?_⟩
    have hs := test_add_left t hq (unit i) (unit j) (unit k)
    simpa only [ht, zero_add] using hs.symm
  · rintro ⟨h2, h3⟩
    intro x y
    change test t x y = 0
    refine zero_of_units (fun v => test t x v)
      (fun v v' => test_add_right t hq x v v') (fun j => ?_) y
    refine zero_of_units (fun u => test t u (unit j)) (fun u u' => ?_)
      (fun i => h2 i j) x
    change test t (u + u') (unit j) = test t u (unit j) + test t u' (unit j)
    rw [test_add_left t hq u u' (unit j), three_zero t hq h3 u u' (unit j), add_zero]

end Gruppen2048.Binary.Third.Pairing.Fold
