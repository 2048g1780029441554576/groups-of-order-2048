module

public import Gruppen2048.CubicPlaneKeys

/-!
# Fixpunkte gemischter Tensoren

Ein Basiswechsel hält einen gemischten Tensor genau dann fest, wenn er seine
beiden Linientensoren einzeln festhält oder miteinander vertauscht. Dazu wird
die Wirkung der Basiswechsel auf den normierten Linien beschrieben.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Intrinsic

variable {d : ℕ}

/-- Ein gemischter Tensor ist genau dann fest, wenn seine beiden
Linientensoren festgehalten oder vertauscht werden. -/
theorem mixed_fixed (P : First d) (u v : Line d) (hne : u.l ≠ v.l) :
    tensorMove P (mixedTensor u.l v.l u.b v.b) = mixedTensor u.l v.l u.b v.b ↔
      (tensorMove P u.tensor = u.tensor ∧ tensorMove P v.tensor = v.tensor) ∨
      (tensorMove P u.tensor = v.tensor ∧ tensorMove P v.tensor = u.tensor) := by
  -- Die Voraussetzungen bleiben beim Zurückziehen erhalten.
  have hp : pullForm P u.l ≠ pullForm P v.l :=
    fun h => hne (pureEq_pull_inj P h)
  have hub : pullForm P u.b ≠ 0 := pureEq_pull_ne_zero P u.nz
  have hul : pullForm P u.b ≠ pullForm P u.l :=
    fun h => u.ne (pureEq_pull_inj P h)
  have hvb : pullForm P v.b ≠ 0 := pureEq_pull_ne_zero P v.nz
  have hvl : pullForm P v.b ≠ pullForm P v.l :=
    fun h => v.ne (pureEq_pull_inj P h)
  have h := mixedTensor_eq
    (pullForm P u.l) (pullForm P v.l) (pullForm P u.b) (pullForm P v.b)
    u.l v.l u.b v.b hp hub hul hvb hvl hne u.nz u.ne v.nz v.ne
  rw [← mixedTensor_move P u.l v.l u.b v.b, ← lineTensor_move P u.l u.b,
    ← lineTensor_move P v.l v.b] at h
  exact h

/-- Die Identität zieht jede Linearform auf sich selbst zurück. -/
theorem actLine_pull_one (l : Covec d) : pullForm (1 : First d) l = l := by
  apply LinearMap.ext
  intro x
  rfl

/-- Das Zurückziehen ist mit Produkten verträglich. -/
theorem actLine_pull_mul (P Q : First d) (l : Covec d) :
    pullForm (P * Q) l = pullForm P (pullForm Q l) := by
  apply LinearMap.ext
  intro x
  rfl

/-- Die Identität hält jeden Linientensor fest. -/
theorem actLine_move_one (l b : Covec d) :
    tensorMove (1 : First d) (lineTensor l b) = lineTensor l b := by
  rw [lineTensor_move (1 : First d) l b, actLine_pull_one l, actLine_pull_one b]

/-- Auf Linientensoren ist die Bewegung mit Produkten verträglich. -/
theorem actLine_move_mul (P Q : First d) (l b : Covec d) :
    tensorMove (P * Q) (lineTensor l b) =
      tensorMove P (tensorMove Q (lineTensor l b)) := by
  rw [lineTensor_move (P * Q) l b, lineTensor_move Q l b,
    lineTensor_move P (pullForm Q l) (pullForm Q b),
    actLine_pull_mul P Q l, actLine_pull_mul P Q b]

/-- Ein Linientensor ist ein gemischter Tensor mit verschwindendem zweiten
Summanden. -/
theorem actLine_mixed_zero (l b : Covec d) :
    mixedTensor l 0 b 0 = lineTensor l b := by
  funext x
  have hz : (0 : Covec d) x = 0 := rfl
  have h0 : lineTensor (0 : Covec d) (0 : Covec d) x = 0 := by
    change ((0 : Covec d) x + (0 : Covec d) x * (0 : Covec d) x) •
      (((0 : Covec d), 1) : Target d) = 0
    rw [hz, mul_zero, add_zero, zero_smul]
  change lineTensor l b x + lineTensor (0 : Covec d) (0 : Covec d) x =
    lineTensor l b x
  rw [h0, add_zero]

/-- Jeder Linientensor liegt im vollen Tensorraum. -/
theorem actLine_inside (l b : Covec d) : tensorIn (lineTensor l b) ⊤ := by
  have h : tensorIn (mixedTensor l 0 b 0) ⊤ := mixedTensor_inside _ _ _ _
  rw [actLine_mixed_zero l b] at h
  exact h

/-- Der Träger eines nicht ausgearteten Linientensors ist nicht null. -/
theorem actLine_span_ne_bot (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    tensorSpan (lineTensor l b) ≠ ⊥ := by
  intro h
  have hr := lineTensor_rank l b hb hl
  rw [tensor_rows_finrank _ (actLine_inside l b), h, finrank_bot] at hr
  exact absurd hr (by decide)

/-- Jeder nicht ausgeartete Linientensor besitzt eine normierte Linie. -/
theorem actLine_key (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    ∃ a : Line d, a.tensor = lineTensor l b :=
  LineKey.of_line (actLine_span_ne_bot l b hb hl) (actLine_move_one l b)

/-- Auch der bewegte Tensor einer Linie gehört zu einer normierten Linie. -/
theorem actLine_exists (P : First d) (u : Line d) :
    ∃ a : Line d, a.tensor = tensorMove P u.tensor := by
  obtain ⟨a, ha⟩ := actLine_key (pullForm P u.l) (pullForm P u.b)
    (pureEq_pull_ne_zero P u.nz) (fun h => u.ne (pureEq_pull_inj P h))
  exact ⟨a, ha.trans (lineTensor_move P u.l u.b).symm⟩

/-- Die Wirkung eines Basiswechsels auf den normierten Linien. -/
noncomputable def actLine (P : First d) (u : Line d) : Line d :=
  Classical.choose (actLine_exists P u)

/-- Die bewegte Linie stellt den bewegten Tensor dar. -/
theorem actLine_tensor (P : First d) (u : Line d) :
    (actLine P u).tensor = tensorMove P u.tensor :=
  Classical.choose_spec (actLine_exists P u)

/-- Der Tensor der bewegten Linie in zurückgezogenen Linearformen. -/
theorem actLine_lineTensor (P : First d) (u : Line d) :
    lineTensor (actLine P u).l (actLine P u).b =
      lineTensor (pullForm P u.l) (pullForm P u.b) :=
  (actLine_tensor P u).trans (lineTensor_move P u.l u.b)

/-- Die Trägerform der bewegten Linie ist die zurückgezogene Trägerform. -/
theorem actLine_l (P : First d) (u : Line d) :
    (actLine P u).l = pullForm P u.l :=
  ((lineTensor_eq _ _ _ _ (actLine P u).nz (actLine P u).ne).mp
    (actLine_lineTensor P u)).1

/-- Die zweite Form der bewegten Linie ist bis auf die Trägerform die
zurückgezogene zweite Form. -/
theorem actLine_b (P : First d) (u : Line d) :
    (actLine P u).b = pullForm P u.b ∨
      (actLine P u).b = pullForm P u.b + pullForm P u.l := by
  have h := ((lineTensor_eq _ _ _ _ (actLine P u).nz (actLine P u).ne).mp
    (actLine_lineTensor P u)).2
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr
      (h.trans (congrArg (fun m => pullForm P u.b + m) (actLine_l P u)))

/-- Gleichheit mit einer bewegten Linie lässt sich an den Tensoren prüfen. -/
theorem actLine_eq_iff (P : First d) (u v : Line d) :
    actLine P u = v ↔ tensorMove P u.tensor = v.tensor :=
  ⟨fun h => (actLine_tensor P u).symm.trans (congrArg LineKey.tensor h),
    fun h => LineKey.tensor_inj ((actLine_tensor P u).trans h)⟩

/-- Die Identität hält jede Linie fest. -/
theorem actLine_one (u : Line d) : actLine (1 : First d) u = u :=
  (actLine_eq_iff 1 u u).mpr (actLine_move_one u.l u.b)

/-- Die Wirkung auf den Linien ist mit Produkten verträglich. -/
theorem actLine_mul (P Q : First d) (u : Line d) :
    actLine (P * Q) u = actLine P (actLine Q u) := by
  refine (actLine_eq_iff (P * Q) u (actLine P (actLine Q u))).mpr ?_
  rw [actLine_tensor P (actLine Q u), actLine_tensor Q u]
  exact actLine_move_mul P Q u.l u.b

/-- Der inverse Basiswechsel macht die Wirkung rückgängig. -/
theorem actLine_inv_act (P : First d) (u : Line d) :
    actLine P⁻¹ (actLine P u) = u := by
  rw [← actLine_mul, inv_mul_cancel, actLine_one]

/-- Jeder Basiswechsel wirkt injektiv auf den Linien. -/
theorem actLine_injective (P : First d) :
    Function.Injective (actLine P) := by
  intro u v h
  have hh := congrArg (actLine P⁻¹) h
  rw [actLine_inv_act P u, actLine_inv_act P v] at hh
  exact hh

/-- Ein gemischter Tensor ist genau dann fest, wenn der Basiswechsel seine
beiden Linien festhält oder vertauscht. -/
theorem mixed_fixed_actLine (P : First d) (u v : Line d) (hne : u.l ≠ v.l) :
    tensorMove P (mixedTensor u.l v.l u.b v.b) = mixedTensor u.l v.l u.b v.b ↔
      (actLine P u = u ∧ actLine P v = v) ∨
      (actLine P u = v ∧ actLine P v = u) :=
  (mixed_fixed P u v hne).trans
    (or_congr
      (and_congr (actLine_eq_iff P u u).symm (actLine_eq_iff P v v).symm)
      (and_congr (actLine_eq_iff P u v).symm (actLine_eq_iff P v u).symm))

end Gruppen2048.Binary.Third.Plane
