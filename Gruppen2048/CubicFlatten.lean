module

public import Gruppen2048.CubicRawBasis

/-! Die Abflachung der Blockdaten zu einem einzigen Bitvektor ist injektiv.
Außerdem werden die Koordinaten der Bilder der Basisabbildungen
`spoke i (C.symm (unit p))` unter `raw` explizit angegeben. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

/-! ### Hilfssätze über Einheitsvektoren und Charakteristik zwei -/

/-- Jeder Vektor ist die Linearkombination der Einheitsvektoren mit seinen
Koordinaten als Koeffizienten. -/
theorem flattenAux_sum_units (x : Vec k) : ∑ i, x i • unit i = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change x j * (if j = j then (1 : F) else 0) = x j
    rw [ite_eq_left (rfl : j = j), mul_one]
  · intro i _ hij
    change x i * (if i = j then (1 : F) else 0) = 0
    rw [ite_eq_right hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Lineare Abbildungen, die auf allen Einheitsvektoren übereinstimmen,
sind gleich. -/
theorem flattenAux_hom_ext {X Y : Vec k →ₗ[F] V}
    (h : ∀ i : Fin k, X (unit i) = Y (unit i)) : X = Y := by
  apply LinearMap.ext
  intro x
  rw [← flattenAux_sum_units x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul X, map_smul Y, h i]

/-- Über dem Zweierkörper stimmen Differenz und Summe überein. -/
theorem flattenAux_sub (a b : F) : a - b = a + b := by
  have h2 : (1 : F) + 1 = 0 := by decide
  have hb : b + b = 0 := by
    calc
      b + b = (1 + 1) * b := by rw [add_mul, one_mul]
      _ = 0 := by rw [h2, zero_mul]
  rw [sub_eq_iff_eq_add, add_assoc, hb, add_zero]

/-! ### Fallunterscheidung nach der Blocknummer -/

theorem flattenAux_cases_zero {α : Type} (b : α) (g : Fin k → α) :
    (Fin.cases b g (0 : Fin (k+1)) : α) = b := by
  rfl

theorem flattenAux_cases_succ {α : Type} (b : α) (g : Fin k → α) (a : Fin k) :
    (Fin.cases b g a.succ : α) = g a := by
  rfl

/-- Block null enthält die Auswertung. -/
theorem flattenAux_row_zero (D : Blocks k V) : rowAt D 0 = D.2.2 := by
  rfl

/-- Die übrigen Blöcke enthalten die Werte auf den Einheitsvektoren. -/
theorem flattenAux_row_succ (D : Blocks k V) (a : Fin k) :
    rowAt D a.succ = D.1 (unit a) := by
  rfl

/-! ### Injektivität der Abflachung -/

/-- Die Abflachung verliert keine Information: Aus den Koordinaten aller
Blöcke lassen sich die Blockdaten zurückgewinnen. -/
theorem flatten_injective (C : V ≃ₗ[F] Vec m) (k : ℕ) :
    Function.Injective (flatten C k) := by
  intro X Y h
  -- Zuerst stimmen alle Zeilen überein.
  have hrow : ∀ j : Fin (k+1), rowAt X j = rowAt Y j := by
    intro j
    apply C.injective
    funext p
    exact ((flatten_apply C X j p).symm.trans
      (congrFun h (finProdFinEquiv (j,p)))).trans (flatten_apply C Y j p)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply flattenAux_hom_ext
    intro a
    exact ((flattenAux_row_succ X a).symm.trans (hrow a.succ)).trans
      (flattenAux_row_succ Y a)
  · -- Der mittlere Block lebt auf dem Nullraum.
    apply LinearMap.ext
    intro v
    have hv : v = 0 := by
      funext i
      exact i.elim0
    rw [hv, map_zero, map_zero]
  · exact ((flattenAux_row_zero X).symm.trans (hrow 0)).trans
      (flattenAux_row_zero Y)

/-! ### Koordinaten der Bilder der Basisabbildungen -/

/-- Koordinaten eines skalierten Basisvektors. -/
theorem flattenAux_coord (C : V ≃ₗ[F] Vec m) (c : F) (p z : Fin m) :
    C (c • C.symm (unit p)) z = if p = z then c else 0 := by
  rw [map_smul, LinearEquiv.apply_symm_apply]
  change c * (if p = z then (1 : F) else 0) = _
  by_cases h : p = z
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Block null des Bildes einer Speiche. -/
theorem flattenAux_raw_zero (f : V →ₗ[F] V) (A : First k) (x : Vec k)
    (i : Fin k) (w : V) :
    rowAt (k := k) (V := V)
      (raw f A (0 : Vec 0 →ₗ[F] Vec k) x (spoke i w)) 0 = x i • w := by
  refine (flattenAux_row_zero _).trans ?_
  rfl

/-- Die übrigen Blöcke des Bildes einer Speiche. -/
theorem flattenAux_raw_succ (f : V →ₗ[F] V) (A : First k) (x : Vec k)
    (i a : Fin k) (w : V) :
    rowAt (k := k) (V := V)
      (raw f A (0 : Vec 0 →ₗ[F] Vec k) x (spoke i w)) a.succ =
      f ((unit a : Vec k) i • w) - (A (unit a)) i • w := by
  refine (flattenAux_row_succ _ a).trans ?_
  rfl

/-- Explizite Koordinaten von `raw` auf den Basisabbildungen
`spoke i (C.symm (unit p))`. -/
theorem flatten_raw (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (x : Vec k) (i : Fin k) (p : Fin m) (j : Fin (k+1)) (z : Fin m) :
    flatten C k (raw f A (0 : Vec 0 →ₗ[F] Vec k) x (spoke i (C.symm (unit p))))
        (finProdFinEquiv (j,z)) =
      (if i.succ = j then C (f (C.symm (unit p))) z else 0) +
      (if p = z then
        (Fin.cases (x i) (fun a : Fin k => A (unit a) i) j : F) else 0) := by
  rw [flatten_apply]
  cases j using Fin.cases with
  | zero =>
    -- Auswertungsblock: Der Defektanteil verschwindet.
    have h3 : (Fin.cases (x i) (fun b : Fin k => A (unit b) i)
        (0 : Fin (k+1)) : F) = x i :=
      flattenAux_cases_zero _ _
    rw [flattenAux_raw_zero, ite_eq_right (Fin.succ_ne_zero i), zero_add, h3]
    exact flattenAux_coord C (x i) p z
  | succ a =>
    -- Defektblock: Die Differenz wird in Koordinaten zerlegt.
    have h1 : C (rowAt (k := k) (V := V)
        (raw f A (0 : Vec 0 →ₗ[F] Vec k) x (spoke i (C.symm (unit p)))) a.succ) z =
        C (f ((unit a : Vec k) i • C.symm (unit p))) z -
          C ((A (unit a)) i • C.symm (unit p)) z := by
      rw [flattenAux_raw_succ]
      exact congrFun (map_sub C (f ((unit a : Vec k) i • C.symm (unit p)))
        ((A (unit a)) i • C.symm (unit p))) z
    have h3 : (Fin.cases (x i) (fun b : Fin k => A (unit b) i) a.succ : F) =
        A (unit a) i :=
      flattenAux_cases_succ _ _ _
    rw [h1, flattenAux_coord C ((A (unit a)) i) p z, h3]
    by_cases h : i = a
    · have hu : (unit a : Vec k) i = 1 := by
        change (if a = i then (1 : F) else 0) = 1
        exact ite_eq_left h.symm
      rw [hu, one_smul, ite_eq_left (congrArg Fin.succ h)]
      exact flattenAux_sub _ _
    · have hu : (unit a : Vec k) i = 0 := by
        change (if a = i then (1 : F) else 0) = 0
        exact ite_eq_right (fun e : a = i => h e.symm)
      have hs : ¬ i.succ = a.succ := fun e => h (Fin.succ_inj.mp e)
      rw [hu, zero_smul, map_zero f, map_zero C, ite_eq_right hs]
      exact flattenAux_sub (0 : F) _

end Gruppen2048.Binary.Third.Pairing
