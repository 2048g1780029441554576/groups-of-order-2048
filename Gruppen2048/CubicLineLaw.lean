module

public import Gruppen2048.CubicLineTensor
public import Mathlib.Tactic.Ring

/-!
# Das Gesetz für Tensoren mit eindimensionalem Träger

Jede Abbildung `lineTensor l b` erfüllt das Tensorgesetz. Umgekehrt ist jede
Lösung `t` des Tensorgesetzes, deren skalare Bilder quadratisch sind und deren
Werte auf der Geraden zu `(l,1)` liegen, von dieser Gestalt. Der Fall `l = 0`
ist eingeschlossen; dort ist die skalare Komponente selbst additiv.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Skalare Komponente der Polarform. -/
theorem lineLaw_pol_snd (t : TensorFn d) (x y : Vec d) :
    (tensorPol t x y).2 = (t (x + y)).2 - (t x).2 - (t y).2 := rfl

/-- Ausgewertete erste Komponente der Polarform. -/
theorem lineLaw_pol_fst (t : TensorFn d) (x y z : Vec d) :
    (tensorPol t x y).1 z = (t (x + y)).1 z - (t x).1 z - (t y).1 z := rfl

/-- Ausgewertete erste Komponente eines Geradentensors. -/
theorem lineLaw_fst_apply (l b : Covec d) (x y : Vec d) :
    (lineTensor l b x).1 y = (b x + l x * b x) * l y := rfl

/-- Eine additive skalare Funktion ist über dem Primkörper linear. -/
def lineAdditive (f : Vec d → F) (h : ∀ x y, f (x + y) = f x + f y) : Covec d where
  toFun := f
  map_add' := h
  map_smul' c x := by
    change f (c • x) = c • f x
    have h0 : f 0 = 0 := by
      have h1 := h 0 0
      rw [add_zero (0 : Vec d)] at h1
      have h2 : f 0 + f 0 = f 0 + 0 := h1.symm.trans (add_zero (f 0)).symm
      exact add_left_cancel h2
    rcases scalar_cases c with hc | hc
    · simp only [hc, zero_smul, h0]
    · simp only [hc, one_smul]

theorem lineAdditive_apply (f : Vec d → F) (h : ∀ x y, f (x + y) = f x + f y)
    (x : Vec d) : lineAdditive f h x = f x := rfl

/-- Auflösen der skalaren Gleichung in Charakteristik zwei. -/
theorem lineLaw_solve (p q r : F) (h : p + (p * q + r) = 0) : r = p + q * p := by
  rcases scalar_cases p with rfl | rfl <;>
  rcases scalar_cases q with rfl | rfl <;>
  rcases scalar_cases r with rfl | rfl <;>
  revert h <;> decide

/-- Jeder Geradentensor erfüllt das Tensorgesetz. -/
theorem lineTensor_law (l b : Covec d) : tensorLaw (lineTensor l b) := by
  intro x y
  simp only [lineLaw_pol_snd, lineLaw_pol_fst, lineTensor_snd, lineLaw_fst_apply,
    map_add]
  rcases scalar_cases (b x) with h1 | h1 <;>
  rcases scalar_cases (b y) with h2 | h2 <;>
  rcases scalar_cases (l x) with h3 | h3 <;>
  rcases scalar_cases (l y) with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;> decide

/-- Sind alle skalaren Bilder quadratisch, so ist die skalare Komponente der
Polarform im ersten Argument additiv. -/
theorem lineLaw_pol_add (t : TensorFn d) (hq : tensorIn t ⊤) (x y z : Vec d) :
    (tensorPol t (x + y) z).2 = (tensorPol t x z).2 + (tensorPol t y z).2 := by
  obtain ⟨a, -, ha⟩ := hq (fromField ∘ₗ LinearMap.snd F (Covec d) F)
  have hv : ∀ u : Vec d, (t u).2 = diag a u 0 := fun u => (congrFun (ha u) 0).symm
  have h : diag a (x + y + z) 0 - diag a (x + y) 0 - diag a z 0 =
      (diag a (x + z) 0 - diag a x 0 - diag a z 0) +
        (diag a (y + z) 0 - diag a y 0 - diag a z 0) :=
    congrFun (pol_diag_add a x y z) 0
  rw [lineLaw_pol_snd, lineLaw_pol_snd, lineLaw_pol_snd]
  simp only [hv]
  exact h

/-- Liegen die Werte auf der Geraden zu `(l,1)`, so wird das Tensorgesetz zu
einer Gleichung für die skalare Komponente. -/
theorem lineLaw_scalar (l : Covec d) (t : TensorFn d) (ht : tensorLaw t)
    (hs : ∀ x, (t x).1 = (t x).2 • l) (x y : Vec d) :
    (tensorPol t x y).2 + ((tensorPol t x y).2 * l x + (t x).2 * l y) = 0 := by
  have e : ∀ u v : Vec d, (t u).1 v = (t u).2 * l v :=
    fun u v => LinearMap.congr_fun (hs u) v
  have h1 : (tensorPol t x y).1 x = (tensorPol t x y).2 * l x := by
    rw [lineLaw_pol_fst, lineLaw_pol_snd, e (x + y) x, e x x, e y x]
    ring
  have h := ht x y
  rw [h1, e x y] at h
  exact h

/-- Ein Tensor auf der Geraden zu `(l,1)` ist durch seine skalare Komponente
bestimmt. -/
theorem lineTensor_of_snd (l b : Covec d) (t : TensorFn d)
    (hs : ∀ x, (t x).1 = (t x).2 • l)
    (h : ∀ x, (t x).2 = b x + l x * b x) : t = lineTensor l b := by
  funext x
  refine Prod.ext ?_ ?_
  · rw [hs x, h x, lineTensor_fst]
  · exact (h x).trans (lineTensor_snd l b x).symm

/-- Die Lösungen des Tensorgesetzes auf der Geraden zu `(l,1)` sind genau von
der Gestalt `lineTensor l b`; der Fall `l = 0` ist zugelassen. -/
theorem tensorLaw_line (l : Covec d) (t : TensorFn d) (ht : tensorLaw t)
    (hq : tensorIn t ⊤) (hs : ∀ x, (t x).1 = (t x).2 • l) :
    ∃ b : Covec d, t = lineTensor l b := by
  have e := lineLaw_scalar l t ht hs
  by_cases hz : ∃ z, l z = 1
  · -- Eine Stelle mit `l z = 1` liefert `b` als Polarform gegen `z`.
    obtain ⟨z, hz⟩ := hz
    refine ⟨lineAdditive (fun x => (tensorPol t x z).2)
      (fun x y => lineLaw_pol_add t hq x y z), ?_⟩
    refine lineTensor_of_snd l _ t hs fun x => ?_
    change (t x).2 = (tensorPol t x z).2 + l x * (tensorPol t x z).2
    have h := e x z
    rw [hz, mul_one (t x).2] at h
    exact lineLaw_solve _ _ _ h
  · -- Andernfalls verschwindet `l`, und die skalare Komponente ist additiv.
    have hx : ∀ x, l x = 0 := fun x =>
      (scalar_cases (l x)).resolve_right fun h => hz ⟨x, h⟩
    have hadd : ∀ x y, (t (x + y)).2 = (t x).2 + (t y).2 := by
      intro x y
      have h := e x y
      simp only [hx, mul_zero, add_zero] at h
      rw [lineLaw_pol_snd, sub_sub, sub_eq_zero] at h
      exact h
    refine ⟨lineAdditive (fun x => (t x).2) hadd, ?_⟩
    refine lineTensor_of_snd l _ t hs fun x => ?_
    simp only [hx, zero_mul, add_zero, lineAdditive_apply]

end Gruppen2048.Binary.Third
